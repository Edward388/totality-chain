/-
  lib/AOmega6Q5R70Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R70 above the chunks (182 inner nodes, 1 holes, 180 chunks in 12 modules, 227579 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R70C00
import lib.AOmega6Q5R70C01
import lib.AOmega6Q5R70C02
import lib.AOmega6Q5R70C03
import lib.AOmega6Q5R70C04
import lib.AOmega6Q5R70C05
import lib.AOmega6Q5R70C06
import lib.AOmega6Q5R70C07
import lib.AOmega6Q5R70C08
import lib.AOmega6Q5R70C09
import lib.AOmega6Q5R70C10
import lib.AOmega6Q5R70C11

set_option maxRecDepth 100000

namespace LibAOmega6Q5R70Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R70C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨38, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R70C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R70C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨38, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R70C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R70C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨38, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R70C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R70C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨38, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R70C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R70C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨38, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R70C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R70C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨38, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R70C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R70C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨38, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R70C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R70C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨38, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R70C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R70C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨38, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R70C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R70C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨38, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R70C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R70C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨38, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R70C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R70C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨38, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R70C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R70C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨38, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R70C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R70C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨38, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R70C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R70C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨38, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R70C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R70C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨38, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R70C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R70C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨38, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R70C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R70C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨38, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R70C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R70C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨38, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R70C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R70C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨38, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R70C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R70C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨38, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R70C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R70C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨38, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R70C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R70C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨38, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R70C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R70C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨38, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R70C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R70C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨38, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R70C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R70C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨38, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R70C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R70C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨38, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R70C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R70C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨38, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R70C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R70C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨38, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R70C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R70C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨38, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R70C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R70C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨38, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R70C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R70C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨38, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R70C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R70C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨38, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R70C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R70C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨38, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R70C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R70C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨38, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R70C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R70C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨38, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R70C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R70C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨38, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R70C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R70C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨38, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R70C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R70C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨38, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R70C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R70C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨38, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R70C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R70C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨38, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R70C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R70C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨38, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R70C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R70C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨38, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R70C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R70C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨38, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R70C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R70C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨38, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R70C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R70C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨38, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R70C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R70C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨38, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R70C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R70C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨38, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R70C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R70C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨38, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R70C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R70C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨38, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R70C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R70C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨38, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R70C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R70C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨38, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R70C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R70C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨38, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R70C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R70C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨38, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R70C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R70C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨38, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R70C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R70C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨38, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R70C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R70C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨38, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R70C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R70C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨38, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R70C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R70C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨38, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R70C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R70C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨38, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R70C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R70C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨38, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R70C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R70C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨38, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R70C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R70C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨38, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R70C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R70C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨38, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R70C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R70C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨38, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R70C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R70C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨38, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R70C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R70C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨38, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R70C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R70C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨38, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R70C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R70C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨38, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R70C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R70C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨38, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R70C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R70C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨38, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R70C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R70C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨38, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R70C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R70C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨38, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R70C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R70C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨38, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R70C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R70C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨38, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R70C00.ok149

def hc154 : HCert := HCert.base LibAOmega6Q5R70C00.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨38, none, 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R70C00.ok154

def hc158 : HCert := HCert.base LibAOmega6Q5R70C00.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨233, (some 237), 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R70C00.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R70C00.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R70C00.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R70C00.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R70C00.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R70C00.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R70C00.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R70C00.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, (some 1)⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R70C00.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R70C00.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 1, (some 1)⟩, ⟨238, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R70C00.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R70C00.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R70C00.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R70C00.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R70C00.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R70C00.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R70C00.ok174

def hc176 : HCert := HCert.base LibAOmega6Q5R70C00.c176
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q5R70C00.ok176

def hc178 : HCert := HCert.base LibAOmega6Q5R70C00.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R70C00.ok178

def hc180 : HCert := HCert.base LibAOmega6Q5R70C00.c180
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 3, (some 3)⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q5R70C00.ok180

def hc182 : HCert := HCert.base LibAOmega6Q5R70C00.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 2, (some 2)⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R70C00.ok182

def hc184 : HCert := HCert.base LibAOmega6Q5R70C00.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 3, (some 3)⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R70C00.ok184

def hc186 : HCert := HCert.base LibAOmega6Q5R70C00.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 2, (some 2)⟩, ⟨238, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R70C00.ok186

def hc188 : HCert := HCert.base LibAOmega6Q5R70C00.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 3, (some 3)⟩, ⟨238, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R70C00.ok188

def hc190 : HCert := HCert.base LibAOmega6Q5R70C00.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R70C00.ok190

def hc192 : HCert := HCert.base LibAOmega6Q5R70C00.c192
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q5R70C00.ok192

def hc194 : HCert := HCert.base LibAOmega6Q5R70C00.c194
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc194 = true := base_okH LibAOmega6Q5R70C00.ok194

def hc196 : HCert := HCert.base LibAOmega6Q5R70C00.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 4, (some 4)⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R70C00.ok196

def hc198 : HCert := HCert.base LibAOmega6Q5R70C00.c198
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 5, (some 5)⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc198 = true := base_okH LibAOmega6Q5R70C00.ok198

def hc200 : HCert := HCert.base LibAOmega6Q5R70C00.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 4, (some 4)⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R70C00.ok200

def hc203 : HCert := HCert.base LibAOmega6Q5R70C00.c203
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc203 = true := base_okH LibAOmega6Q5R70C00.ok203

def hc205 : HCert := HCert.base LibAOmega6Q5R70C00.c205
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, (some 5)⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc205 = true := base_okH LibAOmega6Q5R70C00.ok205

def hc207 : HCert := HCert.base LibAOmega6Q5R70C00.c207
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc207 = true := base_okH LibAOmega6Q5R70C00.ok207

def hc209 : HCert := HCert.base LibAOmega6Q5R70C00.c209
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc209 = true := base_okH LibAOmega6Q5R70C00.ok209

def hc211 : HCert := HCert.base LibAOmega6Q5R70C00.c211
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc211 = true := base_okH LibAOmega6Q5R70C00.ok211

def hc213 : HCert := HCert.base LibAOmega6Q5R70C00.c213
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc213 = true := base_okH LibAOmega6Q5R70C00.ok213

def hc216 : HCert := HCert.base LibAOmega6Q5R70C00.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, (some 6)⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R70C00.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R70C00.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, (some 7)⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R70C00.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R70C00.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, (some 477), 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R70C00.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R70C00.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, (some 957), 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R70C00.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R70C00.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, (some 965), 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R70C00.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R70C00.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, (some 1933), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R70C00.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R70C00.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, (some 1947), 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R70C00.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R70C00.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, (some 3897), 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R70C00.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R70C00.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, (some 3905), 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R70C00.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R70C00.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, (some 7813), 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R70C00.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R70C00.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, (some 7815), 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R70C00.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R70C01.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, (some 15633), 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R70C01.ok238

def hc239 : HCert := HCert.base LibAOmega6Q5R70C02.c239
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨15634, none, 1, none⟩] hc239 = true := base_okH LibAOmega6Q5R70C02.ok239

def hc241 : HCert := HCert.base LibAOmega6Q5R70C02.c241
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, (some 7)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc241 = true := base_okH LibAOmega6Q5R70C02.ok241

def hc243 : HCert := HCert.base LibAOmega6Q5R70C02.c243
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, (some 6)⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc243 = true := base_okH LibAOmega6Q5R70C02.ok243

def hc245 : HCert := HCert.base LibAOmega6Q5R70C02.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, (some 7)⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R70C02.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R70C02.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, (some 477), 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R70C02.ok247

def hc249 : HCert := HCert.base LibAOmega6Q5R70C02.c249
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, (some 957), 1, none⟩] hc249 = true := base_okH LibAOmega6Q5R70C02.ok249

def hc251 : HCert := HCert.base LibAOmega6Q5R70C02.c251
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, (some 965), 1, none⟩] hc251 = true := base_okH LibAOmega6Q5R70C02.ok251

def hc253 : HCert := HCert.base LibAOmega6Q5R70C02.c253
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, (some 1933), 1, none⟩] hc253 = true := base_okH LibAOmega6Q5R70C02.ok253

def hc255 : HCert := HCert.base LibAOmega6Q5R70C02.c255
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, (some 1947), 1, none⟩] hc255 = true := base_okH LibAOmega6Q5R70C02.ok255

def hc257 : HCert := HCert.base LibAOmega6Q5R70C02.c257
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, (some 3897), 1, none⟩] hc257 = true := base_okH LibAOmega6Q5R70C02.ok257

def hc259 : HCert := HCert.base LibAOmega6Q5R70C02.c259
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, (some 3905), 1, none⟩] hc259 = true := base_okH LibAOmega6Q5R70C02.ok259

def hc261 : HCert := HCert.base LibAOmega6Q5R70C02.c261
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, (some 7813), 1, none⟩] hc261 = true := base_okH LibAOmega6Q5R70C02.ok261

def hc263 : HCert := HCert.base LibAOmega6Q5R70C02.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, (some 7815), 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R70C02.ok263

def hc265 : HCert := HCert.base LibAOmega6Q5R70C03.c265
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, (some 15633), 1, none⟩] hc265 = true := base_okH LibAOmega6Q5R70C03.ok265

def hc266 : HCert := HCert.base LibAOmega6Q5R70C04.c266
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨15634, none, 1, none⟩] hc266 = true := base_okH LibAOmega6Q5R70C04.ok266

def hc268 : HCert := HCert.base LibAOmega6Q5R70C04.c268
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] hc268 = true := base_okH LibAOmega6Q5R70C04.ok268

def hc270 : HCert := HCert.base LibAOmega6Q5R70C04.c270
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, (some 5)⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] hc270 = true := base_okH LibAOmega6Q5R70C04.ok270

def hc272 : HCert := HCert.base LibAOmega6Q5R70C04.c272
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 5, (some 5)⟩, ⟨238, none, 1, none⟩] hc272 = true := base_okH LibAOmega6Q5R70C04.ok272

def hc274 : HCert := HCert.base LibAOmega6Q5R70C04.c274
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc274 = true := base_okH LibAOmega6Q5R70C04.ok274

def hc276 : HCert := HCert.base LibAOmega6Q5R70C04.c276
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc276 = true := base_okH LibAOmega6Q5R70C04.ok276

def hc278 : HCert := HCert.base LibAOmega6Q5R70C04.c278
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc278 = true := base_okH LibAOmega6Q5R70C04.ok278

def hc280 : HCert := HCert.base LibAOmega6Q5R70C04.c280
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc280 = true := base_okH LibAOmega6Q5R70C04.ok280

def hc283 : HCert := HCert.base LibAOmega6Q5R70C04.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, (some 6)⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R70C04.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R70C04.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, (some 7)⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R70C04.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R70C04.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, (some 6)⟩, ⟨238, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R70C04.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R70C04.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, (some 7)⟩, ⟨238, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R70C04.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R70C04.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, (some 477), 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R70C04.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R70C04.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, (some 957), 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R70C04.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R70C04.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, (some 965), 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R70C04.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R70C04.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, (some 1933), 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R70C04.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R70C04.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, (some 1947), 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R70C04.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R70C04.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, (some 3897), 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R70C04.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R70C04.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, (some 3905), 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R70C04.ok303

def hc305 : HCert := HCert.base LibAOmega6Q5R70C04.c305
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, (some 7813), 1, none⟩] hc305 = true := base_okH LibAOmega6Q5R70C04.ok305

def hc307 : HCert := HCert.base LibAOmega6Q5R70C04.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, (some 7815), 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R70C04.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R70C05.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, (some 15633), 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R70C05.ok309

def hc310 : HCert := HCert.base LibAOmega6Q5R70C06.c310
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨15634, none, 1, none⟩] hc310 = true := base_okH LibAOmega6Q5R70C06.ok310

def hc312 : HCert := HCert.base LibAOmega6Q5R70C06.c312
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, (some 7)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc312 = true := base_okH LibAOmega6Q5R70C06.ok312

def hc314 : HCert := HCert.base LibAOmega6Q5R70C06.c314
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, (some 6)⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc314 = true := base_okH LibAOmega6Q5R70C06.ok314

def hc316 : HCert := HCert.base LibAOmega6Q5R70C06.c316
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, (some 7)⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc316 = true := base_okH LibAOmega6Q5R70C06.ok316

def hc318 : HCert := HCert.base LibAOmega6Q5R70C06.c318
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, (some 6)⟩, ⟨238, none, 1, none⟩] hc318 = true := base_okH LibAOmega6Q5R70C06.ok318

def hc320 : HCert := HCert.base LibAOmega6Q5R70C06.c320
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, (some 7)⟩, ⟨238, none, 1, none⟩] hc320 = true := base_okH LibAOmega6Q5R70C06.ok320

def hc322 : HCert := HCert.base LibAOmega6Q5R70C06.c322
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, (some 477), 1, none⟩] hc322 = true := base_okH LibAOmega6Q5R70C06.ok322

def hc324 : HCert := HCert.base LibAOmega6Q5R70C06.c324
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, (some 957), 1, none⟩] hc324 = true := base_okH LibAOmega6Q5R70C06.ok324

def hc326 : HCert := HCert.base LibAOmega6Q5R70C06.c326
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, (some 965), 1, none⟩] hc326 = true := base_okH LibAOmega6Q5R70C06.ok326

def hc328 : HCert := HCert.base LibAOmega6Q5R70C06.c328
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, (some 1933), 1, none⟩] hc328 = true := base_okH LibAOmega6Q5R70C06.ok328

def hc330 : HCert := HCert.base LibAOmega6Q5R70C06.c330
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, (some 1947), 1, none⟩] hc330 = true := base_okH LibAOmega6Q5R70C06.ok330

def hc332 : HCert := HCert.base LibAOmega6Q5R70C06.c332
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, (some 3897), 1, none⟩] hc332 = true := base_okH LibAOmega6Q5R70C06.ok332

def hc334 : HCert := HCert.base LibAOmega6Q5R70C06.c334
theorem hok334 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, (some 3905), 1, none⟩] hc334 = true := base_okH LibAOmega6Q5R70C06.ok334

def hc336 : HCert := HCert.base LibAOmega6Q5R70C06.c336
theorem hok336 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, (some 7813), 1, none⟩] hc336 = true := base_okH LibAOmega6Q5R70C06.ok336

def hc338 : HCert := HCert.base LibAOmega6Q5R70C06.c338
theorem hok338 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, (some 7815), 1, none⟩] hc338 = true := base_okH LibAOmega6Q5R70C06.ok338

def hc340 : HCert := HCert.base LibAOmega6Q5R70C07.c340
theorem hok340 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, (some 15633), 1, none⟩] hc340 = true := base_okH LibAOmega6Q5R70C07.ok340

def hc341 : HCert := HCert.base LibAOmega6Q5R70C08.c341
theorem hok341 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨15634, none, 1, none⟩] hc341 = true := base_okH LibAOmega6Q5R70C08.ok341

def hc343 : HCert := HCert.base LibAOmega6Q5R70C08.c343
theorem hok343 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨38, none, 1, none⟩] hc343 = true := base_okH LibAOmega6Q5R70C08.ok343

def hc345 : HCert := HCert.base LibAOmega6Q5R70C09.c345
theorem hok345 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨38, none, 1, none⟩] hc345 = true := base_okH LibAOmega6Q5R70C09.ok345

def hc347 : HCert := HCert.base LibAOmega6Q5R70C09.c347
theorem hok347 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨38, none, 1, none⟩] hc347 = true := base_okH LibAOmega6Q5R70C09.ok347

def hc349 : HCert := HCert.base LibAOmega6Q5R70C10.c349
theorem hok349 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨38, none, 1, none⟩] hc349 = true := base_okH LibAOmega6Q5R70C10.ok349

def hc351 : HCert := HCert.base LibAOmega6Q5R70C10.c351
theorem hok351 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨38, none, 1, none⟩] hc351 = true := base_okH LibAOmega6Q5R70C10.ok351

def hc353 : HCert := HCert.base LibAOmega6Q5R70C10.c353
theorem hok353 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨38, none, 1, none⟩] hc353 = true := base_okH LibAOmega6Q5R70C10.ok353

def hc355 : HCert := HCert.base LibAOmega6Q5R70C10.c355
theorem hok355 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨38, none, 1, none⟩] hc355 = true := base_okH LibAOmega6Q5R70C10.ok355

def hc357 : HCert := HCert.base LibAOmega6Q5R70C10.c357
theorem hok357 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨38, none, 1, none⟩] hc357 = true := base_okH LibAOmega6Q5R70C10.ok357

def hc359 : HCert := HCert.base LibAOmega6Q5R70C10.c359
theorem hok359 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨38, none, 1, none⟩] hc359 = true := base_okH LibAOmega6Q5R70C10.ok359

def hc361 : HCert := HCert.base LibAOmega6Q5R70C10.c361
theorem hok361 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨38, none, 1, none⟩] hc361 = true := base_okH LibAOmega6Q5R70C10.ok361

def hc362 : HCert := HCert.base LibAOmega6Q5R70C11.c362
theorem hok362 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨263, none, 1, none⟩, ⟨38, none, 1, none⟩] hc362 = true := base_okH LibAOmega6Q5R70C11.ok362

def hc152 : HCert := HCert.hole
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨229, none, 1, none⟩] hc152 = true := hole_okH (by decide)

def hc151 : HCert := HCert.tight 4 hc152
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨38, none, 1, none⟩] hc151 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨38, none, 1, none⟩] 4 hc152 (by decide) hok152

def hc237 : HCert := HCert.splitP 5 15633 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, none, 1, none⟩] hc237 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, none, 1, none⟩] 5 15633 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitP 5 7815 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, none, 1, none⟩] hc235 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, none, 1, none⟩] 5 7815 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitP 5 7813 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, none, 1, none⟩] hc233 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, none, 1, none⟩] 5 7813 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitP 5 3905 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, none, 1, none⟩] hc231 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, none, 1, none⟩] 5 3905 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitP 5 3897 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, none, 1, none⟩] hc229 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, none, 1, none⟩] 5 3897 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitP 5 1947 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, none, 1, none⟩] hc227 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, none, 1, none⟩] 5 1947 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitP 5 1933 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, none, 1, none⟩] hc225 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, none, 1, none⟩] 5 1933 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitP 5 965 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, none, 1, none⟩] hc223 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, none, 1, none⟩] 5 965 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitP 5 957 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, none, 1, none⟩] hc221 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, none, 1, none⟩] 5 957 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitP 5 477 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc219 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 5 477 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitE 3 7 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc217 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 3 7 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 3 6 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc215 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 3 6 hc216 hc217 (by decide) hok216 hok217

def hc264 : HCert := HCert.splitP 5 15633 hc265 hc266
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, none, 1, none⟩] hc264 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7816, none, 1, none⟩] 5 15633 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitP 5 7815 hc263 hc264
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, none, 1, none⟩] hc262 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨7814, none, 1, none⟩] 5 7815 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitP 5 7813 hc261 hc262
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, none, 1, none⟩] hc260 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3906, none, 1, none⟩] 5 7813 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitP 5 3905 hc259 hc260
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, none, 1, none⟩] hc258 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨3898, none, 1, none⟩] 5 3905 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitP 5 3897 hc257 hc258
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, none, 1, none⟩] hc256 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1948, none, 1, none⟩] 5 3897 hc257 hc258 (by decide) hok257 hok258

def hc254 : HCert := HCert.splitP 5 1947 hc255 hc256
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, none, 1, none⟩] hc254 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨1934, none, 1, none⟩] 5 1947 hc255 hc256 (by decide) hok255 hok256

def hc252 : HCert := HCert.splitP 5 1933 hc253 hc254
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, none, 1, none⟩] hc252 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨966, none, 1, none⟩] 5 1933 hc253 hc254 (by decide) hok253 hok254

def hc250 : HCert := HCert.splitP 5 965 hc251 hc252
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, none, 1, none⟩] hc250 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨958, none, 1, none⟩] 5 965 hc251 hc252 (by decide) hok251 hok252

def hc248 : HCert := HCert.splitP 5 957 hc249 hc250
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, none, 1, none⟩] hc248 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨478, none, 1, none⟩] 5 957 hc249 hc250 (by decide) hok249 hok250

def hc246 : HCert := HCert.splitP 5 477 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc246 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 5 477 hc247 hc248 (by decide) hok247 hok248

def hc244 : HCert := HCert.splitE 3 7 hc245 hc246
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc244 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 3 7 hc245 hc246 (by decide) hok245 hok246

def hc242 : HCert := HCert.splitE 3 6 hc243 hc244
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc242 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 3 6 hc243 hc244 (by decide) hok243 hok244

def hc240 : HCert := HCert.splitE 2 7 hc241 hc242
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc240 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 2 7 hc241 hc242 (by decide) hok241 hok242

def hc214 : HCert := HCert.splitE 2 6 hc215 hc240
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc214 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 2 6 hc215 hc240 (by decide) hok215 hok240

def hc212 : HCert := HCert.splitE 1 7 hc213 hc214
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc212 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 1 7 hc213 hc214 (by decide) hok213 hok214

def hc210 : HCert := HCert.splitE 1 6 hc211 hc212
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc210 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 1 6 hc211 hc212 (by decide) hok211 hok212

def hc208 : HCert := HCert.splitE 0 7 hc209 hc210
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc208 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 0 7 hc209 hc210 (by decide) hok209 hok210

def hc206 : HCert := HCert.splitE 0 6 hc207 hc208
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc206 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 0 6 hc207 hc208 (by decide) hok207 hok208

def hc204 : HCert := HCert.splitE 3 5 hc205 hc206
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc204 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 3 5 hc205 hc206 (by decide) hok205 hok206

def hc202 : HCert := HCert.splitE 1 5 hc203 hc204
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] hc202 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, (some 4)⟩, ⟨238, none, 1, none⟩] 1 5 hc203 hc204 (by decide) hok203 hok204

def hc308 : HCert := HCert.splitP 5 15633 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, none, 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, none, 1, none⟩] 5 15633 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 5 7815 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, none, 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, none, 1, none⟩] 5 7815 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitP 5 7813 hc305 hc306
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, none, 1, none⟩] 5 7813 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitP 5 3905 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, none, 1, none⟩] hc302 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, none, 1, none⟩] 5 3905 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitP 5 3897 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, none, 1, none⟩] hc300 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, none, 1, none⟩] 5 3897 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitP 5 1947 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, none, 1, none⟩] hc298 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, none, 1, none⟩] 5 1947 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitP 5 1933 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, none, 1, none⟩] hc296 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, none, 1, none⟩] 5 1933 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitP 5 965 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, none, 1, none⟩] hc294 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, none, 1, none⟩] 5 965 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitP 5 957 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, none, 1, none⟩] hc292 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, none, 1, none⟩] 5 957 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitP 5 477 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, none, 1, none⟩] hc290 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, none, 1, none⟩] 5 477 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitE 4 7 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, none⟩, ⟨238, none, 1, none⟩] hc288 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, none⟩, ⟨238, none, 1, none⟩] 4 7 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitE 4 6 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc286 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 4 6 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitE 3 7 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc284 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 3 7 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitE 3 6 hc283 hc284
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc282 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 3 6 hc283 hc284 (by decide) hok283 hok284

def hc339 : HCert := HCert.splitP 5 15633 hc340 hc341
theorem hok339 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, none, 1, none⟩] hc339 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7816, none, 1, none⟩] 5 15633 hc340 hc341 (by decide) hok340 hok341

def hc337 : HCert := HCert.splitP 5 7815 hc338 hc339
theorem hok337 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, none, 1, none⟩] hc337 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨7814, none, 1, none⟩] 5 7815 hc338 hc339 (by decide) hok338 hok339

def hc335 : HCert := HCert.splitP 5 7813 hc336 hc337
theorem hok335 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, none, 1, none⟩] hc335 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3906, none, 1, none⟩] 5 7813 hc336 hc337 (by decide) hok336 hok337

def hc333 : HCert := HCert.splitP 5 3905 hc334 hc335
theorem hok333 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, none, 1, none⟩] hc333 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨3898, none, 1, none⟩] 5 3905 hc334 hc335 (by decide) hok334 hok335

def hc331 : HCert := HCert.splitP 5 3897 hc332 hc333
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, none, 1, none⟩] hc331 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1948, none, 1, none⟩] 5 3897 hc332 hc333 (by decide) hok332 hok333

def hc329 : HCert := HCert.splitP 5 1947 hc330 hc331
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, none, 1, none⟩] hc329 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨1934, none, 1, none⟩] 5 1947 hc330 hc331 (by decide) hok330 hok331

def hc327 : HCert := HCert.splitP 5 1933 hc328 hc329
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, none, 1, none⟩] hc327 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨966, none, 1, none⟩] 5 1933 hc328 hc329 (by decide) hok328 hok329

def hc325 : HCert := HCert.splitP 5 965 hc326 hc327
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, none, 1, none⟩] hc325 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨958, none, 1, none⟩] 5 965 hc326 hc327 (by decide) hok326 hok327

def hc323 : HCert := HCert.splitP 5 957 hc324 hc325
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, none, 1, none⟩] hc323 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨478, none, 1, none⟩] 5 957 hc324 hc325 (by decide) hok324 hok325

def hc321 : HCert := HCert.splitP 5 477 hc322 hc323
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, none, 1, none⟩] hc321 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 8, none⟩, ⟨238, none, 1, none⟩] 5 477 hc322 hc323 (by decide) hok322 hok323

def hc319 : HCert := HCert.splitE 4 7 hc320 hc321
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, none⟩, ⟨238, none, 1, none⟩] hc319 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 7, none⟩, ⟨238, none, 1, none⟩] 4 7 hc320 hc321 (by decide) hok320 hok321

def hc317 : HCert := HCert.splitE 4 6 hc318 hc319
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc317 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 8, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 4 6 hc318 hc319 (by decide) hok318 hok319

def hc315 : HCert := HCert.splitE 3 7 hc316 hc317
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc315 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 7, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 3 7 hc316 hc317 (by decide) hok316 hok317

def hc313 : HCert := HCert.splitE 3 6 hc314 hc315
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc313 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 8, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 3 6 hc314 hc315 (by decide) hok314 hok315

def hc311 : HCert := HCert.splitE 2 7 hc312 hc313
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc311 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 2 7 hc312 hc313 (by decide) hok312 hok313

def hc281 : HCert := HCert.splitE 2 6 hc282 hc311
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc281 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 2 6 hc282 hc311 (by decide) hok282 hok311

def hc279 : HCert := HCert.splitE 1 7 hc280 hc281
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc279 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 1 7 hc280 hc281 (by decide) hok280 hok281

def hc277 : HCert := HCert.splitE 1 6 hc278 hc279
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc277 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 1 6 hc278 hc279 (by decide) hok278 hok279

def hc275 : HCert := HCert.splitE 0 7 hc276 hc277
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc275 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 0 7 hc276 hc277 (by decide) hok276 hok277

def hc273 : HCert := HCert.splitE 0 6 hc274 hc275
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] hc273 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 6, none⟩, ⟨238, none, 1, none⟩] 0 6 hc274 hc275 (by decide) hok274 hok275

def hc271 : HCert := HCert.splitE 4 5 hc272 hc273
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] hc271 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 6, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] 4 5 hc272 hc273 (by decide) hok272 hok273

def hc269 : HCert := HCert.splitE 3 5 hc270 hc271
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] hc269 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] 3 5 hc270 hc271 (by decide) hok270 hok271

def hc267 : HCert := HCert.splitE 1 5 hc268 hc269
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] hc267 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 5, none⟩, ⟨238, none, 1, none⟩] 1 5 hc268 hc269 (by decide) hok268 hok269

def hc201 : HCert := HCert.splitE 4 4 hc202 hc267
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc201 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 5, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 4 4 hc202 hc267 (by decide) hok202 hok267

def hc199 : HCert := HCert.splitE 3 4 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc199 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 3 4 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitE 2 5 hc198 hc199
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc197 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 2 5 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitE 2 4 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc195 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 2 4 hc196 hc197 (by decide) hok196 hok197

def hc193 : HCert := HCert.splitE 1 4 hc194 hc195
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc193 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 1 4 hc194 hc195 (by decide) hok194 hok195

def hc191 : HCert := HCert.splitE 0 5 hc192 hc193
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc191 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 0 5 hc192 hc193 (by decide) hok192 hok193

def hc189 : HCert := HCert.splitE 0 4 hc190 hc191
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] hc189 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 4, none⟩, ⟨238, none, 1, none⟩] 0 4 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitE 4 3 hc188 hc189
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 3, none⟩, ⟨238, none, 1, none⟩] hc187 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 3, none⟩, ⟨238, none, 1, none⟩] 4 3 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitE 4 2 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc185 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 4, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 4 2 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitE 3 3 hc184 hc185
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 3, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc183 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 3, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 3 3 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitE 3 2 hc182 hc183
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc181 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 3 2 hc182 hc183 (by decide) hok182 hok183

def hc179 : HCert := HCert.splitE 2 3 hc180 hc181
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc179 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 2 3 hc180 hc181 (by decide) hok180 hok181

def hc177 : HCert := HCert.splitE 2 2 hc178 hc179
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc177 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 2 2 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitE 1 3 hc176 hc177
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc175 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 1 3 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitE 1 2 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc173 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 1 2 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitE 0 3 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc171 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 0 3 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitE 0 2 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] hc169 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 2, none⟩, ⟨238, none, 1, none⟩] 0 2 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitE 4 1 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc167 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 2, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] 4 1 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitE 3 1 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc165 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] 3 1 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitE 1 1 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc163 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] 1 1 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitE 2 1 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc161 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] 2 1 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitE 0 1 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] hc159 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨238, none, 1, none⟩] 0 1 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 5 237 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨233, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨233, none, 1, none⟩] 5 237 hc158 hc159 (by decide) hok158 hok159

def hc156 : HCert := HCert.tight 4 hc157
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨38, none, 1, none⟩] hc156 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨38, none, 1, none⟩] 4 hc157 (by decide) hok157

def hc360 : HCert := HCert.splitP 4 262 hc361 hc362
theorem hok360 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨262, none, 1, none⟩, ⟨38, none, 1, none⟩] hc360 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨262, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 262 hc361 hc362 (by decide) hok361 hok362

def hc358 : HCert := HCert.splitP 4 261 hc359 hc360
theorem hok358 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨257, none, 1, none⟩, ⟨38, none, 1, none⟩] hc358 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨257, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 261 hc359 hc360 (by decide) hok359 hok360

def hc356 : HCert := HCert.splitP 4 256 hc357 hc358
theorem hok356 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨256, none, 1, none⟩, ⟨38, none, 1, none⟩] hc356 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨256, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 256 hc357 hc358 (by decide) hok357 hok358

def hc354 : HCert := HCert.splitP 4 255 hc355 hc356
theorem hok354 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨251, none, 1, none⟩, ⟨38, none, 1, none⟩] hc354 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨251, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 255 hc355 hc356 (by decide) hok355 hok356

def hc352 : HCert := HCert.splitP 4 250 hc353 hc354
theorem hok352 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨250, none, 1, none⟩, ⟨38, none, 1, none⟩] hc352 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨250, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 250 hc353 hc354 (by decide) hok353 hok354

def hc350 : HCert := HCert.splitP 4 249 hc351 hc352
theorem hok350 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨241, none, 1, none⟩, ⟨38, none, 1, none⟩] hc350 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨241, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 249 hc351 hc352 (by decide) hok351 hok352

def hc348 : HCert := HCert.splitP 4 240 hc349 hc350
theorem hok348 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨240, none, 1, none⟩, ⟨38, none, 1, none⟩] hc348 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨240, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 240 hc349 hc350 (by decide) hok349 hok350

def hc346 : HCert := HCert.splitP 4 239 hc347 hc348
theorem hok346 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨239, none, 1, none⟩, ⟨38, none, 1, none⟩] hc346 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨239, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 239 hc347 hc348 (by decide) hok347 hok348

def hc344 : HCert := HCert.splitP 4 238 hc345 hc346
theorem hok344 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨238, none, 1, none⟩, ⟨38, none, 1, none⟩] hc344 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨238, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 238 hc345 hc346 (by decide) hok345 hok346

def hc342 : HCert := HCert.splitP 4 237 hc343 hc344
theorem hok342 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨233, none, 1, none⟩, ⟨38, none, 1, none⟩] hc342 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨233, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 237 hc343 hc344 (by decide) hok343 hok344

def hc155 : HCert := HCert.splitP 4 232 hc156 hc342
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, none, 1, none⟩, ⟨38, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨232, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 232 hc156 hc342 (by decide) hok156 hok342

def hc153 : HCert := HCert.splitP 4 231 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨229, none, 1, none⟩, ⟨38, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨229, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 231 hc154 hc155 (by decide) hok154 hok155

def hc150 : HCert := HCert.splitP 4 228 hc151 hc153
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨228, none, 1, none⟩, ⟨38, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨228, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 228 hc151 hc153 (by decide) hok151 hok153

def hc148 : HCert := HCert.splitP 4 227 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨227, none, 1, none⟩, ⟨38, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨227, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 227 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 4 226 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨226, none, 1, none⟩, ⟨38, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨226, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 226 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 4 225 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨223, none, 1, none⟩, ⟨38, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨223, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 225 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 4 222 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨222, none, 1, none⟩, ⟨38, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨222, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 222 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 4 221 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨211, none, 1, none⟩, ⟨38, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨211, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 221 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 210 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨210, none, 1, none⟩, ⟨38, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨210, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 210 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 209 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨199, none, 1, none⟩, ⟨38, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨199, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 209 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 198 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨198, none, 1, none⟩, ⟨38, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨198, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 198 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 197 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨197, none, 1, none⟩, ⟨38, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨197, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 197 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 196 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨196, none, 1, none⟩, ⟨38, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨196, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 196 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 195 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨193, none, 1, none⟩, ⟨38, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨193, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 195 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 192 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨192, none, 1, none⟩, ⟨38, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨192, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 192 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 191 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨191, none, 1, none⟩, ⟨38, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨191, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 191 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 190 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨190, none, 1, none⟩, ⟨38, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨190, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 190 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 189 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨181, none, 1, none⟩, ⟨38, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨181, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 189 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 180 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨180, none, 1, none⟩, ⟨38, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨180, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 180 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 179 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨179, none, 1, none⟩, ⟨38, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨179, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 179 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 178 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨178, none, 1, none⟩, ⟨38, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨178, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 178 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 177 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨173, none, 1, none⟩, ⟨38, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨173, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 177 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 172 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨172, none, 1, none⟩, ⟨38, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨172, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 172 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 171 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨167, none, 1, none⟩, ⟨38, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨167, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 171 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 166 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨166, none, 1, none⟩, ⟨38, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨166, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 166 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 165 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨163, none, 1, none⟩, ⟨38, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨163, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 165 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 162 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨162, none, 1, none⟩, ⟨38, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨162, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 162 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 161 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨157, none, 1, none⟩, ⟨38, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨157, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 161 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 156 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨156, none, 1, none⟩, ⟨38, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨156, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 156 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 155 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨151, none, 1, none⟩, ⟨38, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨151, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 155 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 150 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨150, none, 1, none⟩, ⟨38, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨150, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 150 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 149 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨149, none, 1, none⟩, ⟨38, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨149, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 149 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 148 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨148, none, 1, none⟩, ⟨38, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨148, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 148 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 147 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨139, none, 1, none⟩, ⟨38, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨139, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 147 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 138 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨138, none, 1, none⟩, ⟨38, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨138, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 138 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 137 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨137, none, 1, none⟩, ⟨38, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨137, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 137 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 136 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨136, none, 1, none⟩, ⟨38, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨136, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 136 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 135 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨131, none, 1, none⟩, ⟨38, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨131, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 135 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 130 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨130, none, 1, none⟩, ⟨38, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨130, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 130 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 129 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨127, none, 1, none⟩, ⟨38, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨127, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 129 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 126 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨126, none, 1, none⟩, ⟨38, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨126, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 126 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 125 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨113, none, 1, none⟩, ⟨38, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨113, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 125 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 112 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨112, none, 1, none⟩, ⟨38, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨112, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 112 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 111 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨109, none, 1, none⟩, ⟨38, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨109, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 111 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 108 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨108, none, 1, none⟩, ⟨38, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨108, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 108 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 107 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨107, none, 1, none⟩, ⟨38, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨107, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 107 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 106 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨106, none, 1, none⟩, ⟨38, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨106, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 106 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 105 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨103, none, 1, none⟩, ⟨38, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨103, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 105 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 102 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨102, none, 1, none⟩, ⟨38, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨102, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 102 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 101 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨101, none, 1, none⟩, ⟨38, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨101, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 101 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 100 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨100, none, 1, none⟩, ⟨38, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨100, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 100 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 99 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨97, none, 1, none⟩, ⟨38, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨97, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 99 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 96 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨96, none, 1, none⟩, ⟨38, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨96, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 96 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 95 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨89, none, 1, none⟩, ⟨38, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨89, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 95 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 88 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨88, none, 1, none⟩, ⟨38, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨88, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 88 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 87 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨83, none, 1, none⟩, ⟨38, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨83, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 87 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 82 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨82, none, 1, none⟩, ⟨38, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨82, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 82 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 81 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨79, none, 1, none⟩, ⟨38, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨79, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 81 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 78 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨78, none, 1, none⟩, ⟨38, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨78, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 78 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 77 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨73, none, 1, none⟩, ⟨38, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨73, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 77 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 72 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨72, none, 1, none⟩, ⟨38, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨72, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 72 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 71 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨71, none, 1, none⟩, ⟨38, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨71, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 71 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 70 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨70, none, 1, none⟩, ⟨38, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨70, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 70 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 69 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨67, none, 1, none⟩, ⟨38, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨67, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 69 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 66 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨66, none, 1, none⟩, ⟨38, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨66, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 66 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 65 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨61, none, 1, none⟩, ⟨38, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨61, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 65 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 60 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨60, none, 1, none⟩, ⟨38, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨60, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 60 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 59 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨59, none, 1, none⟩, ⟨38, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨59, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 59 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 58 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨58, none, 1, none⟩, ⟨38, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨58, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 58 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 57 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨53, none, 1, none⟩, ⟨38, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨53, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 57 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 52 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨52, none, 1, none⟩, ⟨38, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨52, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 52 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 51 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨47, none, 1, none⟩, ⟨38, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨47, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 51 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 46 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨46, none, 1, none⟩, ⟨38, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨46, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 46 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 45 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨43, none, 1, none⟩, ⟨38, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨43, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 45 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 42 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, none, 1, none⟩, ⟨38, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 42 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 41 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, none, 1, none⟩, ⟨38, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 41 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 40 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, none, 1, none⟩, ⟨38, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 40 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 39 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩] 4 39 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R70Box

#print axioms LibAOmega6Q5R70Box.cert_ok

#print axioms LibAOmega6Q5R70Box.hok1
#print axioms LibAOmega6Q5R70Box.hok3
#print axioms LibAOmega6Q5R70Box.hok5
#print axioms LibAOmega6Q5R70Box.hok7
#print axioms LibAOmega6Q5R70Box.hok9
#print axioms LibAOmega6Q5R70Box.hok11
#print axioms LibAOmega6Q5R70Box.hok13
#print axioms LibAOmega6Q5R70Box.hok15
#print axioms LibAOmega6Q5R70Box.hok17
#print axioms LibAOmega6Q5R70Box.hok19
#print axioms LibAOmega6Q5R70Box.hok21
#print axioms LibAOmega6Q5R70Box.hok23
#print axioms LibAOmega6Q5R70Box.hok25
#print axioms LibAOmega6Q5R70Box.hok27
#print axioms LibAOmega6Q5R70Box.hok29
#print axioms LibAOmega6Q5R70Box.hok31
#print axioms LibAOmega6Q5R70Box.hok33
#print axioms LibAOmega6Q5R70Box.hok35
#print axioms LibAOmega6Q5R70Box.hok37
#print axioms LibAOmega6Q5R70Box.hok39
#print axioms LibAOmega6Q5R70Box.hok41
#print axioms LibAOmega6Q5R70Box.hok43
#print axioms LibAOmega6Q5R70Box.hok45
#print axioms LibAOmega6Q5R70Box.hok47
#print axioms LibAOmega6Q5R70Box.hok49
#print axioms LibAOmega6Q5R70Box.hok51
#print axioms LibAOmega6Q5R70Box.hok53
#print axioms LibAOmega6Q5R70Box.hok55
#print axioms LibAOmega6Q5R70Box.hok57
#print axioms LibAOmega6Q5R70Box.hok59
#print axioms LibAOmega6Q5R70Box.hok61
#print axioms LibAOmega6Q5R70Box.hok63
#print axioms LibAOmega6Q5R70Box.hok65
#print axioms LibAOmega6Q5R70Box.hok67
#print axioms LibAOmega6Q5R70Box.hok69
#print axioms LibAOmega6Q5R70Box.hok71
#print axioms LibAOmega6Q5R70Box.hok73
#print axioms LibAOmega6Q5R70Box.hok75
#print axioms LibAOmega6Q5R70Box.hok77
#print axioms LibAOmega6Q5R70Box.hok79
#print axioms LibAOmega6Q5R70Box.hok81
#print axioms LibAOmega6Q5R70Box.hok83
#print axioms LibAOmega6Q5R70Box.hok85
#print axioms LibAOmega6Q5R70Box.hok87
#print axioms LibAOmega6Q5R70Box.hok89
#print axioms LibAOmega6Q5R70Box.hok91
#print axioms LibAOmega6Q5R70Box.hok93
#print axioms LibAOmega6Q5R70Box.hok95
#print axioms LibAOmega6Q5R70Box.hok97
#print axioms LibAOmega6Q5R70Box.hok99
#print axioms LibAOmega6Q5R70Box.hok101
#print axioms LibAOmega6Q5R70Box.hok103
#print axioms LibAOmega6Q5R70Box.hok105
#print axioms LibAOmega6Q5R70Box.hok107
#print axioms LibAOmega6Q5R70Box.hok109
#print axioms LibAOmega6Q5R70Box.hok111
#print axioms LibAOmega6Q5R70Box.hok113
#print axioms LibAOmega6Q5R70Box.hok115
#print axioms LibAOmega6Q5R70Box.hok117
#print axioms LibAOmega6Q5R70Box.hok119
#print axioms LibAOmega6Q5R70Box.hok121
#print axioms LibAOmega6Q5R70Box.hok123
#print axioms LibAOmega6Q5R70Box.hok125
#print axioms LibAOmega6Q5R70Box.hok127
#print axioms LibAOmega6Q5R70Box.hok129
#print axioms LibAOmega6Q5R70Box.hok131
#print axioms LibAOmega6Q5R70Box.hok133
#print axioms LibAOmega6Q5R70Box.hok135
#print axioms LibAOmega6Q5R70Box.hok137
#print axioms LibAOmega6Q5R70Box.hok139
#print axioms LibAOmega6Q5R70Box.hok141
#print axioms LibAOmega6Q5R70Box.hok143
#print axioms LibAOmega6Q5R70Box.hok145
#print axioms LibAOmega6Q5R70Box.hok147
#print axioms LibAOmega6Q5R70Box.hok149
#print axioms LibAOmega6Q5R70Box.hok154
#print axioms LibAOmega6Q5R70Box.hok158
#print axioms LibAOmega6Q5R70Box.hok160
#print axioms LibAOmega6Q5R70Box.hok162
#print axioms LibAOmega6Q5R70Box.hok164
#print axioms LibAOmega6Q5R70Box.hok166
#print axioms LibAOmega6Q5R70Box.hok168
#print axioms LibAOmega6Q5R70Box.hok170
#print axioms LibAOmega6Q5R70Box.hok172
#print axioms LibAOmega6Q5R70Box.hok174
#print axioms LibAOmega6Q5R70Box.hok176
#print axioms LibAOmega6Q5R70Box.hok178
#print axioms LibAOmega6Q5R70Box.hok180
#print axioms LibAOmega6Q5R70Box.hok182
#print axioms LibAOmega6Q5R70Box.hok184
#print axioms LibAOmega6Q5R70Box.hok186
#print axioms LibAOmega6Q5R70Box.hok188
#print axioms LibAOmega6Q5R70Box.hok190
#print axioms LibAOmega6Q5R70Box.hok192
#print axioms LibAOmega6Q5R70Box.hok194
#print axioms LibAOmega6Q5R70Box.hok196
#print axioms LibAOmega6Q5R70Box.hok198
#print axioms LibAOmega6Q5R70Box.hok200
#print axioms LibAOmega6Q5R70Box.hok203
#print axioms LibAOmega6Q5R70Box.hok205
#print axioms LibAOmega6Q5R70Box.hok207
#print axioms LibAOmega6Q5R70Box.hok209
#print axioms LibAOmega6Q5R70Box.hok211
#print axioms LibAOmega6Q5R70Box.hok213
#print axioms LibAOmega6Q5R70Box.hok216
#print axioms LibAOmega6Q5R70Box.hok218
#print axioms LibAOmega6Q5R70Box.hok220
#print axioms LibAOmega6Q5R70Box.hok222
#print axioms LibAOmega6Q5R70Box.hok224
#print axioms LibAOmega6Q5R70Box.hok226
#print axioms LibAOmega6Q5R70Box.hok228
#print axioms LibAOmega6Q5R70Box.hok230
#print axioms LibAOmega6Q5R70Box.hok232
#print axioms LibAOmega6Q5R70Box.hok234
#print axioms LibAOmega6Q5R70Box.hok236
#print axioms LibAOmega6Q5R70Box.hok238
#print axioms LibAOmega6Q5R70Box.hok239
#print axioms LibAOmega6Q5R70Box.hok241
#print axioms LibAOmega6Q5R70Box.hok243
#print axioms LibAOmega6Q5R70Box.hok245
#print axioms LibAOmega6Q5R70Box.hok247
#print axioms LibAOmega6Q5R70Box.hok249
#print axioms LibAOmega6Q5R70Box.hok251
#print axioms LibAOmega6Q5R70Box.hok253
#print axioms LibAOmega6Q5R70Box.hok255
#print axioms LibAOmega6Q5R70Box.hok257
#print axioms LibAOmega6Q5R70Box.hok259
#print axioms LibAOmega6Q5R70Box.hok261
#print axioms LibAOmega6Q5R70Box.hok263
#print axioms LibAOmega6Q5R70Box.hok265
#print axioms LibAOmega6Q5R70Box.hok266
#print axioms LibAOmega6Q5R70Box.hok268
#print axioms LibAOmega6Q5R70Box.hok270
#print axioms LibAOmega6Q5R70Box.hok272
#print axioms LibAOmega6Q5R70Box.hok274
#print axioms LibAOmega6Q5R70Box.hok276
#print axioms LibAOmega6Q5R70Box.hok278
#print axioms LibAOmega6Q5R70Box.hok280
#print axioms LibAOmega6Q5R70Box.hok283
#print axioms LibAOmega6Q5R70Box.hok285
#print axioms LibAOmega6Q5R70Box.hok287
#print axioms LibAOmega6Q5R70Box.hok289
#print axioms LibAOmega6Q5R70Box.hok291
#print axioms LibAOmega6Q5R70Box.hok293
#print axioms LibAOmega6Q5R70Box.hok295
#print axioms LibAOmega6Q5R70Box.hok297
#print axioms LibAOmega6Q5R70Box.hok299
#print axioms LibAOmega6Q5R70Box.hok301
#print axioms LibAOmega6Q5R70Box.hok303
#print axioms LibAOmega6Q5R70Box.hok305
#print axioms LibAOmega6Q5R70Box.hok307
#print axioms LibAOmega6Q5R70Box.hok309
#print axioms LibAOmega6Q5R70Box.hok310
#print axioms LibAOmega6Q5R70Box.hok312
#print axioms LibAOmega6Q5R70Box.hok314
#print axioms LibAOmega6Q5R70Box.hok316
#print axioms LibAOmega6Q5R70Box.hok318
#print axioms LibAOmega6Q5R70Box.hok320
#print axioms LibAOmega6Q5R70Box.hok322
#print axioms LibAOmega6Q5R70Box.hok324
#print axioms LibAOmega6Q5R70Box.hok326
#print axioms LibAOmega6Q5R70Box.hok328
#print axioms LibAOmega6Q5R70Box.hok330
#print axioms LibAOmega6Q5R70Box.hok332
#print axioms LibAOmega6Q5R70Box.hok334
#print axioms LibAOmega6Q5R70Box.hok336
#print axioms LibAOmega6Q5R70Box.hok338
#print axioms LibAOmega6Q5R70Box.hok340
#print axioms LibAOmega6Q5R70Box.hok341
#print axioms LibAOmega6Q5R70Box.hok343
#print axioms LibAOmega6Q5R70Box.hok345
#print axioms LibAOmega6Q5R70Box.hok347
#print axioms LibAOmega6Q5R70Box.hok349
#print axioms LibAOmega6Q5R70Box.hok351
#print axioms LibAOmega6Q5R70Box.hok353
#print axioms LibAOmega6Q5R70Box.hok355
#print axioms LibAOmega6Q5R70Box.hok357
#print axioms LibAOmega6Q5R70Box.hok359
#print axioms LibAOmega6Q5R70Box.hok361
#print axioms LibAOmega6Q5R70Box.hok362
#print axioms LibAOmega6Q5R70Box.hok152
#print axioms LibAOmega6Q5R70Box.hok151
#print axioms LibAOmega6Q5R70Box.hok237
#print axioms LibAOmega6Q5R70Box.hok235
#print axioms LibAOmega6Q5R70Box.hok233
#print axioms LibAOmega6Q5R70Box.hok231
#print axioms LibAOmega6Q5R70Box.hok229
#print axioms LibAOmega6Q5R70Box.hok227
#print axioms LibAOmega6Q5R70Box.hok225
#print axioms LibAOmega6Q5R70Box.hok223
#print axioms LibAOmega6Q5R70Box.hok221
#print axioms LibAOmega6Q5R70Box.hok219
#print axioms LibAOmega6Q5R70Box.hok217
#print axioms LibAOmega6Q5R70Box.hok215
#print axioms LibAOmega6Q5R70Box.hok264
#print axioms LibAOmega6Q5R70Box.hok262
#print axioms LibAOmega6Q5R70Box.hok260
#print axioms LibAOmega6Q5R70Box.hok258
#print axioms LibAOmega6Q5R70Box.hok256
#print axioms LibAOmega6Q5R70Box.hok254
#print axioms LibAOmega6Q5R70Box.hok252
#print axioms LibAOmega6Q5R70Box.hok250
#print axioms LibAOmega6Q5R70Box.hok248
#print axioms LibAOmega6Q5R70Box.hok246
#print axioms LibAOmega6Q5R70Box.hok244
#print axioms LibAOmega6Q5R70Box.hok242
#print axioms LibAOmega6Q5R70Box.hok240
#print axioms LibAOmega6Q5R70Box.hok214
#print axioms LibAOmega6Q5R70Box.hok212
#print axioms LibAOmega6Q5R70Box.hok210
#print axioms LibAOmega6Q5R70Box.hok208
#print axioms LibAOmega6Q5R70Box.hok206
#print axioms LibAOmega6Q5R70Box.hok204
#print axioms LibAOmega6Q5R70Box.hok202
#print axioms LibAOmega6Q5R70Box.hok308
#print axioms LibAOmega6Q5R70Box.hok306
#print axioms LibAOmega6Q5R70Box.hok304
#print axioms LibAOmega6Q5R70Box.hok302
#print axioms LibAOmega6Q5R70Box.hok300
#print axioms LibAOmega6Q5R70Box.hok298
#print axioms LibAOmega6Q5R70Box.hok296
#print axioms LibAOmega6Q5R70Box.hok294
#print axioms LibAOmega6Q5R70Box.hok292
#print axioms LibAOmega6Q5R70Box.hok290
#print axioms LibAOmega6Q5R70Box.hok288
#print axioms LibAOmega6Q5R70Box.hok286
#print axioms LibAOmega6Q5R70Box.hok284
#print axioms LibAOmega6Q5R70Box.hok282
#print axioms LibAOmega6Q5R70Box.hok339
#print axioms LibAOmega6Q5R70Box.hok337
#print axioms LibAOmega6Q5R70Box.hok335
#print axioms LibAOmega6Q5R70Box.hok333
#print axioms LibAOmega6Q5R70Box.hok331
#print axioms LibAOmega6Q5R70Box.hok329
#print axioms LibAOmega6Q5R70Box.hok327
#print axioms LibAOmega6Q5R70Box.hok325
#print axioms LibAOmega6Q5R70Box.hok323
#print axioms LibAOmega6Q5R70Box.hok321
#print axioms LibAOmega6Q5R70Box.hok319
#print axioms LibAOmega6Q5R70Box.hok317
#print axioms LibAOmega6Q5R70Box.hok315
#print axioms LibAOmega6Q5R70Box.hok313
#print axioms LibAOmega6Q5R70Box.hok311
#print axioms LibAOmega6Q5R70Box.hok281
#print axioms LibAOmega6Q5R70Box.hok279
#print axioms LibAOmega6Q5R70Box.hok277
#print axioms LibAOmega6Q5R70Box.hok275
#print axioms LibAOmega6Q5R70Box.hok273
#print axioms LibAOmega6Q5R70Box.hok271
#print axioms LibAOmega6Q5R70Box.hok269
#print axioms LibAOmega6Q5R70Box.hok267
#print axioms LibAOmega6Q5R70Box.hok201
#print axioms LibAOmega6Q5R70Box.hok199
#print axioms LibAOmega6Q5R70Box.hok197
#print axioms LibAOmega6Q5R70Box.hok195
#print axioms LibAOmega6Q5R70Box.hok193
#print axioms LibAOmega6Q5R70Box.hok191
#print axioms LibAOmega6Q5R70Box.hok189
#print axioms LibAOmega6Q5R70Box.hok187
#print axioms LibAOmega6Q5R70Box.hok185
#print axioms LibAOmega6Q5R70Box.hok183
#print axioms LibAOmega6Q5R70Box.hok181
#print axioms LibAOmega6Q5R70Box.hok179
#print axioms LibAOmega6Q5R70Box.hok177
#print axioms LibAOmega6Q5R70Box.hok175
#print axioms LibAOmega6Q5R70Box.hok173
#print axioms LibAOmega6Q5R70Box.hok171
#print axioms LibAOmega6Q5R70Box.hok169
#print axioms LibAOmega6Q5R70Box.hok167
#print axioms LibAOmega6Q5R70Box.hok165
#print axioms LibAOmega6Q5R70Box.hok163
#print axioms LibAOmega6Q5R70Box.hok161
#print axioms LibAOmega6Q5R70Box.hok159
#print axioms LibAOmega6Q5R70Box.hok157
#print axioms LibAOmega6Q5R70Box.hok156
#print axioms LibAOmega6Q5R70Box.hok360
#print axioms LibAOmega6Q5R70Box.hok358
#print axioms LibAOmega6Q5R70Box.hok356
#print axioms LibAOmega6Q5R70Box.hok354
#print axioms LibAOmega6Q5R70Box.hok352
#print axioms LibAOmega6Q5R70Box.hok350
#print axioms LibAOmega6Q5R70Box.hok348
#print axioms LibAOmega6Q5R70Box.hok346
#print axioms LibAOmega6Q5R70Box.hok344
#print axioms LibAOmega6Q5R70Box.hok342
#print axioms LibAOmega6Q5R70Box.hok155
#print axioms LibAOmega6Q5R70Box.hok153
#print axioms LibAOmega6Q5R70Box.hok150
#print axioms LibAOmega6Q5R70Box.hok148
#print axioms LibAOmega6Q5R70Box.hok146
#print axioms LibAOmega6Q5R70Box.hok144
#print axioms LibAOmega6Q5R70Box.hok142
#print axioms LibAOmega6Q5R70Box.hok140
#print axioms LibAOmega6Q5R70Box.hok138
#print axioms LibAOmega6Q5R70Box.hok136
#print axioms LibAOmega6Q5R70Box.hok134
#print axioms LibAOmega6Q5R70Box.hok132
#print axioms LibAOmega6Q5R70Box.hok130
#print axioms LibAOmega6Q5R70Box.hok128
#print axioms LibAOmega6Q5R70Box.hok126
#print axioms LibAOmega6Q5R70Box.hok124
#print axioms LibAOmega6Q5R70Box.hok122
#print axioms LibAOmega6Q5R70Box.hok120
#print axioms LibAOmega6Q5R70Box.hok118
#print axioms LibAOmega6Q5R70Box.hok116
#print axioms LibAOmega6Q5R70Box.hok114
#print axioms LibAOmega6Q5R70Box.hok112
#print axioms LibAOmega6Q5R70Box.hok110
#print axioms LibAOmega6Q5R70Box.hok108
#print axioms LibAOmega6Q5R70Box.hok106
#print axioms LibAOmega6Q5R70Box.hok104
#print axioms LibAOmega6Q5R70Box.hok102
#print axioms LibAOmega6Q5R70Box.hok100
#print axioms LibAOmega6Q5R70Box.hok98
#print axioms LibAOmega6Q5R70Box.hok96
#print axioms LibAOmega6Q5R70Box.hok94
#print axioms LibAOmega6Q5R70Box.hok92
#print axioms LibAOmega6Q5R70Box.hok90
#print axioms LibAOmega6Q5R70Box.hok88
#print axioms LibAOmega6Q5R70Box.hok86
#print axioms LibAOmega6Q5R70Box.hok84
#print axioms LibAOmega6Q5R70Box.hok82
#print axioms LibAOmega6Q5R70Box.hok80
#print axioms LibAOmega6Q5R70Box.hok78
#print axioms LibAOmega6Q5R70Box.hok76
#print axioms LibAOmega6Q5R70Box.hok74
#print axioms LibAOmega6Q5R70Box.hok72
#print axioms LibAOmega6Q5R70Box.hok70
#print axioms LibAOmega6Q5R70Box.hok68
#print axioms LibAOmega6Q5R70Box.hok66
#print axioms LibAOmega6Q5R70Box.hok64
#print axioms LibAOmega6Q5R70Box.hok62
#print axioms LibAOmega6Q5R70Box.hok60
#print axioms LibAOmega6Q5R70Box.hok58
#print axioms LibAOmega6Q5R70Box.hok56
#print axioms LibAOmega6Q5R70Box.hok54
#print axioms LibAOmega6Q5R70Box.hok52
#print axioms LibAOmega6Q5R70Box.hok50
#print axioms LibAOmega6Q5R70Box.hok48
#print axioms LibAOmega6Q5R70Box.hok46
#print axioms LibAOmega6Q5R70Box.hok44
#print axioms LibAOmega6Q5R70Box.hok42
#print axioms LibAOmega6Q5R70Box.hok40
#print axioms LibAOmega6Q5R70Box.hok38
#print axioms LibAOmega6Q5R70Box.hok36
#print axioms LibAOmega6Q5R70Box.hok34
#print axioms LibAOmega6Q5R70Box.hok32
#print axioms LibAOmega6Q5R70Box.hok30
#print axioms LibAOmega6Q5R70Box.hok28
#print axioms LibAOmega6Q5R70Box.hok26
#print axioms LibAOmega6Q5R70Box.hok24
#print axioms LibAOmega6Q5R70Box.hok22
#print axioms LibAOmega6Q5R70Box.hok20
#print axioms LibAOmega6Q5R70Box.hok18
#print axioms LibAOmega6Q5R70Box.hok16
#print axioms LibAOmega6Q5R70Box.hok14
#print axioms LibAOmega6Q5R70Box.hok12
#print axioms LibAOmega6Q5R70Box.hok10
#print axioms LibAOmega6Q5R70Box.hok8
#print axioms LibAOmega6Q5R70Box.hok6
#print axioms LibAOmega6Q5R70Box.hok4
#print axioms LibAOmega6Q5R70Box.hok2
#print axioms LibAOmega6Q5R70Box.hok0
