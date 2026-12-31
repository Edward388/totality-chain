/-
  lib/AOmega6Q5R11Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R11 above the chunks (73 inner nodes, 1 holes, 72 chunks in 5 modules, 95629 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R11C00
import lib.AOmega6Q5R11C01
import lib.AOmega6Q5R11C02
import lib.AOmega6Q5R11C03
import lib.AOmega6Q5R11C04

set_option maxRecDepth 100000

namespace LibAOmega6Q5R11Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R11C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨152, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R11C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R11C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨152, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R11C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R11C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨152, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R11C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R11C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨152, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R11C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R11C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨152, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R11C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R11C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨152, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R11C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R11C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨152, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R11C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R11C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨152, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R11C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R11C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨152, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R11C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R11C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨152, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R11C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R11C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨152, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R11C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R11C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨152, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R11C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R11C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨152, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R11C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R11C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨152, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R11C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R11C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨152, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R11C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R11C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨152, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R11C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R11C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨152, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R11C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R11C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨152, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R11C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R11C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨152, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R11C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R11C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨152, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R11C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R11C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨152, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R11C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R11C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨152, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R11C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R11C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨152, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R11C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R11C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨152, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R11C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R11C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨152, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R11C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R11C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨152, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R11C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R11C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨152, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R11C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R11C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨152, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R11C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R11C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨152, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R11C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R11C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨152, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R11C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R11C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨152, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R11C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R11C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨152, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R11C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R11C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨152, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R11C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R11C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨152, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R11C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R11C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨152, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R11C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R11C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨152, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R11C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R11C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨152, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R11C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R11C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨152, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R11C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R11C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨152, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R11C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R11C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨152, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R11C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R11C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨152, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R11C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R11C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨152, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R11C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R11C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨152, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R11C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R11C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨152, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R11C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R11C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨152, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R11C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R11C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨152, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R11C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R11C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨152, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R11C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R11C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨152, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R11C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R11C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨152, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R11C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R11C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨152, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R11C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R11C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨152, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R11C00.ok101

def hc106 : HCert := HCert.base LibAOmega6Q5R11C00.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨152, none, 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R11C00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R11C00.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨152, none, 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R11C00.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R11C00.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨152, none, 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R11C00.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R11C01.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨152, none, 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R11C01.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R11C01.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨152, none, 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R11C01.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R11C02.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨152, none, 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R11C02.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R11C02.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨152, none, 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R11C02.ok118

def hc120 : HCert := HCert.base LibAOmega6Q5R11C02.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨152, none, 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R11C02.ok120

def hc122 : HCert := HCert.base LibAOmega6Q5R11C02.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨152, none, 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R11C02.ok122

def hc124 : HCert := HCert.base LibAOmega6Q5R11C02.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨152, none, 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R11C02.ok124

def hc126 : HCert := HCert.base LibAOmega6Q5R11C02.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨152, none, 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R11C02.ok126

def hc128 : HCert := HCert.base LibAOmega6Q5R11C03.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨152, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R11C03.ok128

def hc130 : HCert := HCert.base LibAOmega6Q5R11C03.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨152, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R11C03.ok130

def hc132 : HCert := HCert.base LibAOmega6Q5R11C03.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨152, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R11C03.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R11C03.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨152, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R11C03.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R11C03.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨152, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R11C03.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R11C03.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨152, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R11C03.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R11C03.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨152, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R11C03.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R11C03.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨152, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R11C03.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R11C03.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨152, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R11C03.ok144

def hc145 : HCert := HCert.base LibAOmega6Q5R11C04.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨359, none, 1, none⟩, ⟨152, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R11C04.ok145

def hc104 : HCert := HCert.hole
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨293, none, 1, none⟩] hc104 = true := hole_okH (by decide)

def hc103 : HCert := HCert.tight 4 hc104
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨152, none, 1, none⟩] hc103 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨152, none, 1, none⟩] 4 hc104 (by decide) hok104

def hc143 : HCert := HCert.splitP 4 358 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨358, none, 1, none⟩, ⟨152, none, 1, none⟩] hc143 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨358, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 358 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitP 4 357 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨353, none, 1, none⟩, ⟨152, none, 1, none⟩] hc141 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨353, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 357 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitP 4 352 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨352, none, 1, none⟩, ⟨152, none, 1, none⟩] hc139 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨352, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 352 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitP 4 351 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨349, none, 1, none⟩, ⟨152, none, 1, none⟩] hc137 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨349, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 351 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitP 4 348 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨348, none, 1, none⟩, ⟨152, none, 1, none⟩] hc135 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨348, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 348 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitP 4 347 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨347, none, 1, none⟩, ⟨152, none, 1, none⟩] hc133 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨347, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 347 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitP 4 346 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨346, none, 1, none⟩, ⟨152, none, 1, none⟩] hc131 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨346, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 346 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitP 4 345 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨337, none, 1, none⟩, ⟨152, none, 1, none⟩] hc129 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨337, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 345 hc130 hc131 (by decide) hok130 hok131

def hc127 : HCert := HCert.splitP 4 336 hc128 hc129
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨336, none, 1, none⟩, ⟨152, none, 1, none⟩] hc127 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨336, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 336 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitP 4 335 hc126 hc127
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨331, none, 1, none⟩, ⟨152, none, 1, none⟩] hc125 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨331, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 335 hc126 hc127 (by decide) hok126 hok127

def hc123 : HCert := HCert.splitP 4 330 hc124 hc125
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨330, none, 1, none⟩, ⟨152, none, 1, none⟩] hc123 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨330, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 330 hc124 hc125 (by decide) hok124 hok125

def hc121 : HCert := HCert.splitP 4 329 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨317, none, 1, none⟩, ⟨152, none, 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨317, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 329 hc122 hc123 (by decide) hok122 hok123

def hc119 : HCert := HCert.splitP 4 316 hc120 hc121
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨316, none, 1, none⟩, ⟨152, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨316, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 316 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitP 4 315 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨313, none, 1, none⟩, ⟨152, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨313, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 315 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 4 312 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨312, none, 1, none⟩, ⟨152, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨312, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 312 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 4 311 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨311, none, 1, none⟩, ⟨152, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨311, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 311 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 4 310 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨310, none, 1, none⟩, ⟨152, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨310, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 310 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 4 309 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨307, none, 1, none⟩, ⟨152, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨307, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 309 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 4 306 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨306, none, 1, none⟩, ⟨152, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨306, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 306 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 4 305 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨293, none, 1, none⟩, ⟨152, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨293, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 305 hc106 hc107 (by decide) hok106 hok107

def hc102 : HCert := HCert.splitP 4 292 hc103 hc105
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨292, none, 1, none⟩, ⟨152, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨292, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 292 hc103 hc105 (by decide) hok103 hok105

def hc100 : HCert := HCert.splitP 4 291 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨283, none, 1, none⟩, ⟨152, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨283, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 291 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 282 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨282, none, 1, none⟩, ⟨152, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨282, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 282 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 281 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨281, none, 1, none⟩, ⟨152, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨281, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 281 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 280 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨280, none, 1, none⟩, ⟨152, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨280, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 280 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 279 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨277, none, 1, none⟩, ⟨152, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨277, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 279 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 276 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨276, none, 1, none⟩, ⟨152, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨276, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 276 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 275 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨271, none, 1, none⟩, ⟨152, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨271, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 275 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 270 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨270, none, 1, none⟩, ⟨152, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨270, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 270 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 269 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨269, none, 1, none⟩, ⟨152, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨269, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 269 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 268 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨268, none, 1, none⟩, ⟨152, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨268, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 268 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 267 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨263, none, 1, none⟩, ⟨152, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨263, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 267 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 262 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨262, none, 1, none⟩, ⟨152, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨262, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 262 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 261 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨257, none, 1, none⟩, ⟨152, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨257, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 261 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 256 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨256, none, 1, none⟩, ⟨152, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨256, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 256 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 255 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨251, none, 1, none⟩, ⟨152, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨251, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 255 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 250 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨250, none, 1, none⟩, ⟨152, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨250, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 250 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 249 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨241, none, 1, none⟩, ⟨152, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨241, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 249 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 240 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨240, none, 1, none⟩, ⟨152, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨240, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 240 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 239 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨239, none, 1, none⟩, ⟨152, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨239, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 239 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 238 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨238, none, 1, none⟩, ⟨152, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨238, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 238 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 237 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨233, none, 1, none⟩, ⟨152, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨233, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 237 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 232 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨232, none, 1, none⟩, ⟨152, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨232, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 232 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 231 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨229, none, 1, none⟩, ⟨152, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨229, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 231 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 228 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨228, none, 1, none⟩, ⟨152, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨228, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 228 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 227 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨227, none, 1, none⟩, ⟨152, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨227, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 227 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 226 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨226, none, 1, none⟩, ⟨152, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨226, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 226 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 225 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨223, none, 1, none⟩, ⟨152, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨223, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 225 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 222 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨222, none, 1, none⟩, ⟨152, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨222, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 222 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 221 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨211, none, 1, none⟩, ⟨152, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨211, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 221 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 210 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨210, none, 1, none⟩, ⟨152, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨210, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 210 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 209 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨199, none, 1, none⟩, ⟨152, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨199, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 209 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 198 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨198, none, 1, none⟩, ⟨152, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨198, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 198 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 197 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨197, none, 1, none⟩, ⟨152, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨197, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 197 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 196 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨196, none, 1, none⟩, ⟨152, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨196, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 196 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 195 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨193, none, 1, none⟩, ⟨152, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨193, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 195 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 192 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨192, none, 1, none⟩, ⟨152, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨192, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 192 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 191 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨191, none, 1, none⟩, ⟨152, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨191, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 191 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 190 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨190, none, 1, none⟩, ⟨152, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨190, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 190 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 189 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨181, none, 1, none⟩, ⟨152, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨181, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 189 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 180 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨180, none, 1, none⟩, ⟨152, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨180, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 180 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 179 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨179, none, 1, none⟩, ⟨152, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨179, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 179 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 178 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨178, none, 1, none⟩, ⟨152, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨178, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 178 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 177 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨173, none, 1, none⟩, ⟨152, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨173, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 177 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 172 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨172, none, 1, none⟩, ⟨152, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨172, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 172 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 171 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨167, none, 1, none⟩, ⟨152, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨167, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 171 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 166 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨166, none, 1, none⟩, ⟨152, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨166, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 166 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 165 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨163, none, 1, none⟩, ⟨152, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨163, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 165 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 162 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨162, none, 1, none⟩, ⟨152, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨162, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 162 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 161 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨157, none, 1, none⟩, ⟨152, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨157, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 161 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 156 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨156, none, 1, none⟩, ⟨152, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨156, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 156 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 155 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] 4 155 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R11Box

#print axioms LibAOmega6Q5R11Box.cert_ok

#print axioms LibAOmega6Q5R11Box.hok1
#print axioms LibAOmega6Q5R11Box.hok3
#print axioms LibAOmega6Q5R11Box.hok5
#print axioms LibAOmega6Q5R11Box.hok7
#print axioms LibAOmega6Q5R11Box.hok9
#print axioms LibAOmega6Q5R11Box.hok11
#print axioms LibAOmega6Q5R11Box.hok13
#print axioms LibAOmega6Q5R11Box.hok15
#print axioms LibAOmega6Q5R11Box.hok17
#print axioms LibAOmega6Q5R11Box.hok19
#print axioms LibAOmega6Q5R11Box.hok21
#print axioms LibAOmega6Q5R11Box.hok23
#print axioms LibAOmega6Q5R11Box.hok25
#print axioms LibAOmega6Q5R11Box.hok27
#print axioms LibAOmega6Q5R11Box.hok29
#print axioms LibAOmega6Q5R11Box.hok31
#print axioms LibAOmega6Q5R11Box.hok33
#print axioms LibAOmega6Q5R11Box.hok35
#print axioms LibAOmega6Q5R11Box.hok37
#print axioms LibAOmega6Q5R11Box.hok39
#print axioms LibAOmega6Q5R11Box.hok41
#print axioms LibAOmega6Q5R11Box.hok43
#print axioms LibAOmega6Q5R11Box.hok45
#print axioms LibAOmega6Q5R11Box.hok47
#print axioms LibAOmega6Q5R11Box.hok49
#print axioms LibAOmega6Q5R11Box.hok51
#print axioms LibAOmega6Q5R11Box.hok53
#print axioms LibAOmega6Q5R11Box.hok55
#print axioms LibAOmega6Q5R11Box.hok57
#print axioms LibAOmega6Q5R11Box.hok59
#print axioms LibAOmega6Q5R11Box.hok61
#print axioms LibAOmega6Q5R11Box.hok63
#print axioms LibAOmega6Q5R11Box.hok65
#print axioms LibAOmega6Q5R11Box.hok67
#print axioms LibAOmega6Q5R11Box.hok69
#print axioms LibAOmega6Q5R11Box.hok71
#print axioms LibAOmega6Q5R11Box.hok73
#print axioms LibAOmega6Q5R11Box.hok75
#print axioms LibAOmega6Q5R11Box.hok77
#print axioms LibAOmega6Q5R11Box.hok79
#print axioms LibAOmega6Q5R11Box.hok81
#print axioms LibAOmega6Q5R11Box.hok83
#print axioms LibAOmega6Q5R11Box.hok85
#print axioms LibAOmega6Q5R11Box.hok87
#print axioms LibAOmega6Q5R11Box.hok89
#print axioms LibAOmega6Q5R11Box.hok91
#print axioms LibAOmega6Q5R11Box.hok93
#print axioms LibAOmega6Q5R11Box.hok95
#print axioms LibAOmega6Q5R11Box.hok97
#print axioms LibAOmega6Q5R11Box.hok99
#print axioms LibAOmega6Q5R11Box.hok101
#print axioms LibAOmega6Q5R11Box.hok106
#print axioms LibAOmega6Q5R11Box.hok108
#print axioms LibAOmega6Q5R11Box.hok110
#print axioms LibAOmega6Q5R11Box.hok112
#print axioms LibAOmega6Q5R11Box.hok114
#print axioms LibAOmega6Q5R11Box.hok116
#print axioms LibAOmega6Q5R11Box.hok118
#print axioms LibAOmega6Q5R11Box.hok120
#print axioms LibAOmega6Q5R11Box.hok122
#print axioms LibAOmega6Q5R11Box.hok124
#print axioms LibAOmega6Q5R11Box.hok126
#print axioms LibAOmega6Q5R11Box.hok128
#print axioms LibAOmega6Q5R11Box.hok130
#print axioms LibAOmega6Q5R11Box.hok132
#print axioms LibAOmega6Q5R11Box.hok134
#print axioms LibAOmega6Q5R11Box.hok136
#print axioms LibAOmega6Q5R11Box.hok138
#print axioms LibAOmega6Q5R11Box.hok140
#print axioms LibAOmega6Q5R11Box.hok142
#print axioms LibAOmega6Q5R11Box.hok144
#print axioms LibAOmega6Q5R11Box.hok145
#print axioms LibAOmega6Q5R11Box.hok104
#print axioms LibAOmega6Q5R11Box.hok103
#print axioms LibAOmega6Q5R11Box.hok143
#print axioms LibAOmega6Q5R11Box.hok141
#print axioms LibAOmega6Q5R11Box.hok139
#print axioms LibAOmega6Q5R11Box.hok137
#print axioms LibAOmega6Q5R11Box.hok135
#print axioms LibAOmega6Q5R11Box.hok133
#print axioms LibAOmega6Q5R11Box.hok131
#print axioms LibAOmega6Q5R11Box.hok129
#print axioms LibAOmega6Q5R11Box.hok127
#print axioms LibAOmega6Q5R11Box.hok125
#print axioms LibAOmega6Q5R11Box.hok123
#print axioms LibAOmega6Q5R11Box.hok121
#print axioms LibAOmega6Q5R11Box.hok119
#print axioms LibAOmega6Q5R11Box.hok117
#print axioms LibAOmega6Q5R11Box.hok115
#print axioms LibAOmega6Q5R11Box.hok113
#print axioms LibAOmega6Q5R11Box.hok111
#print axioms LibAOmega6Q5R11Box.hok109
#print axioms LibAOmega6Q5R11Box.hok107
#print axioms LibAOmega6Q5R11Box.hok105
#print axioms LibAOmega6Q5R11Box.hok102
#print axioms LibAOmega6Q5R11Box.hok100
#print axioms LibAOmega6Q5R11Box.hok98
#print axioms LibAOmega6Q5R11Box.hok96
#print axioms LibAOmega6Q5R11Box.hok94
#print axioms LibAOmega6Q5R11Box.hok92
#print axioms LibAOmega6Q5R11Box.hok90
#print axioms LibAOmega6Q5R11Box.hok88
#print axioms LibAOmega6Q5R11Box.hok86
#print axioms LibAOmega6Q5R11Box.hok84
#print axioms LibAOmega6Q5R11Box.hok82
#print axioms LibAOmega6Q5R11Box.hok80
#print axioms LibAOmega6Q5R11Box.hok78
#print axioms LibAOmega6Q5R11Box.hok76
#print axioms LibAOmega6Q5R11Box.hok74
#print axioms LibAOmega6Q5R11Box.hok72
#print axioms LibAOmega6Q5R11Box.hok70
#print axioms LibAOmega6Q5R11Box.hok68
#print axioms LibAOmega6Q5R11Box.hok66
#print axioms LibAOmega6Q5R11Box.hok64
#print axioms LibAOmega6Q5R11Box.hok62
#print axioms LibAOmega6Q5R11Box.hok60
#print axioms LibAOmega6Q5R11Box.hok58
#print axioms LibAOmega6Q5R11Box.hok56
#print axioms LibAOmega6Q5R11Box.hok54
#print axioms LibAOmega6Q5R11Box.hok52
#print axioms LibAOmega6Q5R11Box.hok50
#print axioms LibAOmega6Q5R11Box.hok48
#print axioms LibAOmega6Q5R11Box.hok46
#print axioms LibAOmega6Q5R11Box.hok44
#print axioms LibAOmega6Q5R11Box.hok42
#print axioms LibAOmega6Q5R11Box.hok40
#print axioms LibAOmega6Q5R11Box.hok38
#print axioms LibAOmega6Q5R11Box.hok36
#print axioms LibAOmega6Q5R11Box.hok34
#print axioms LibAOmega6Q5R11Box.hok32
#print axioms LibAOmega6Q5R11Box.hok30
#print axioms LibAOmega6Q5R11Box.hok28
#print axioms LibAOmega6Q5R11Box.hok26
#print axioms LibAOmega6Q5R11Box.hok24
#print axioms LibAOmega6Q5R11Box.hok22
#print axioms LibAOmega6Q5R11Box.hok20
#print axioms LibAOmega6Q5R11Box.hok18
#print axioms LibAOmega6Q5R11Box.hok16
#print axioms LibAOmega6Q5R11Box.hok14
#print axioms LibAOmega6Q5R11Box.hok12
#print axioms LibAOmega6Q5R11Box.hok10
#print axioms LibAOmega6Q5R11Box.hok8
#print axioms LibAOmega6Q5R11Box.hok6
#print axioms LibAOmega6Q5R11Box.hok4
#print axioms LibAOmega6Q5R11Box.hok2
#print axioms LibAOmega6Q5R11Box.hok0
