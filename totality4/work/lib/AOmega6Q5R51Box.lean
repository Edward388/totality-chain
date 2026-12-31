/-
  lib/AOmega6Q5R51Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R51 above the chunks (176 inner nodes, 1 holes, 173 chunks in 9 modules, 165329 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R51C00
import lib.AOmega6Q5R51C01
import lib.AOmega6Q5R51C02
import lib.AOmega6Q5R51C03
import lib.AOmega6Q5R51C04
import lib.AOmega6Q5R51C05
import lib.AOmega6Q5R51C06
import lib.AOmega6Q5R51C07
import lib.AOmega6Q5R51C08

set_option maxRecDepth 100000

namespace LibAOmega6Q5R51Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R51C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨140, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R51C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R51C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨140, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R51C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R51C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨140, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R51C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R51C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R51C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R51C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨140, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R51C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R51C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨140, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R51C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R51C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨140, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R51C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R51C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨140, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R51C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R51C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨140, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R51C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R51C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨140, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R51C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R51C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨140, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R51C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R51C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨140, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R51C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R51C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨140, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R51C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R51C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨140, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R51C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R51C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨140, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R51C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R51C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨140, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R51C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R51C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨140, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R51C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R51C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨140, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R51C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R51C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨140, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R51C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R51C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨140, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R51C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R51C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨140, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R51C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R51C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨140, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R51C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R51C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨140, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R51C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R51C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨140, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R51C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R51C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨140, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R51C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R51C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨140, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R51C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R51C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨140, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R51C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R51C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨140, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R51C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R51C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨140, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R51C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R51C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨140, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R51C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R51C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨140, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R51C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R51C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨140, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R51C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R51C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨140, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R51C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R51C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨140, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R51C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R51C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨140, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R51C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R51C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨140, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R51C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R51C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨140, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R51C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R51C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨140, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R51C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R51C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨140, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R51C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R51C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨140, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R51C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R51C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨140, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R51C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R51C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨140, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R51C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R51C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨140, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R51C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R51C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨140, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R51C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R51C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨140, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R51C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R51C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨140, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R51C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R51C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨140, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R51C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R51C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨140, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R51C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R51C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨140, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R51C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R51C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨140, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R51C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R51C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨140, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R51C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R51C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨140, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R51C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R51C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨140, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R51C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R51C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨140, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R51C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R51C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨140, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R51C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R51C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨140, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R51C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R51C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨140, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R51C00.ok113

def hc118 : HCert := HCert.base LibAOmega6Q5R51C00.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨140, none, 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R51C00.ok118

def hc122 : HCert := HCert.base LibAOmega6Q5R51C00.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨311, (some 311), 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R51C00.ok122

def hc124 : HCert := HCert.base LibAOmega6Q5R51C00.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R51C00.ok124

def hc126 : HCert := HCert.base LibAOmega6Q5R51C00.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R51C00.ok126

def hc128 : HCert := HCert.base LibAOmega6Q5R51C00.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, (some 1)⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R51C00.ok128

def hc130 : HCert := HCert.base LibAOmega6Q5R51C00.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 1, (some 1)⟩, ⟨312, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R51C00.ok130

def hc132 : HCert := HCert.base LibAOmega6Q5R51C00.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R51C00.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R51C00.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R51C00.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R51C00.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R51C00.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R51C00.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R51C00.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R51C00.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R51C00.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R51C00.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R51C00.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R51C00.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R51C00.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R51C00.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, (some 2)⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R51C00.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R51C00.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, (some 3)⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R51C00.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R51C00.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 2, (some 2)⟩, ⟨312, none, 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R51C00.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R51C00.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 3, (some 3)⟩, ⟨312, none, 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R51C00.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R51C00.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R51C00.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R51C00.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R51C00.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R51C00.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R51C00.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R51C00.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R51C00.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R51C00.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R51C00.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R51C00.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, (some 4)⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R51C00.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R51C00.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, (some 5)⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R51C00.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R51C00.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 4, (some 4)⟩, ⟨312, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R51C00.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R51C00.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 5, (some 5)⟩, ⟨312, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R51C00.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R51C00.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R51C00.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R51C00.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R51C00.ok174

def hc176 : HCert := HCert.base LibAOmega6Q5R51C00.c176
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q5R51C00.ok176

def hc178 : HCert := HCert.base LibAOmega6Q5R51C00.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R51C00.ok178

def hc180 : HCert := HCert.base LibAOmega6Q5R51C00.c180
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q5R51C00.ok180

def hc182 : HCert := HCert.base LibAOmega6Q5R51C00.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R51C00.ok182

def hc184 : HCert := HCert.base LibAOmega6Q5R51C00.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R51C00.ok184

def hc186 : HCert := HCert.base LibAOmega6Q5R51C00.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, (some 6)⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R51C00.ok186

def hc188 : HCert := HCert.base LibAOmega6Q5R51C00.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, (some 7)⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R51C00.ok188

def hc190 : HCert := HCert.base LibAOmega6Q5R51C00.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 6, (some 6)⟩, ⟨312, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R51C00.ok190

def hc192 : HCert := HCert.base LibAOmega6Q5R51C00.c192
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 7, (some 7)⟩, ⟨312, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q5R51C00.ok192

def hc194 : HCert := HCert.base LibAOmega6Q5R51C00.c194
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨312, (some 625), 1, none⟩] hc194 = true := base_okH LibAOmega6Q5R51C00.ok194

def hc196 : HCert := HCert.base LibAOmega6Q5R51C00.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨626, (some 629), 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R51C00.ok196

def hc198 : HCert := HCert.base LibAOmega6Q5R51C00.c198
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨630, (some 1261), 1, none⟩] hc198 = true := base_okH LibAOmega6Q5R51C00.ok198

def hc200 : HCert := HCert.base LibAOmega6Q5R51C00.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1262, (some 1275), 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R51C00.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R51C00.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1276, (some 2553), 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R51C00.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R51C00.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2554, (some 2555), 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R51C00.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R51C00.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2556, (some 5113), 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R51C00.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R51C00.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5114, (some 5117), 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R51C00.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R51C00.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5118, (some 10237), 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R51C00.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R51C00.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10238, (some 10241), 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R51C00.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R51C00.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10242, (some 20485), 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R51C00.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R51C00.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20486, (some 20505), 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R51C00.ok216

def hc222 : HCert := HCert.base LibAOmega6Q5R51C01.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 25631), 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R51C01.ok222

def hc223 : HCert := HCert.base LibAOmega6Q5R51C02.c223
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨25632, (some 30756), 1, none⟩] hc223 = true := base_okH LibAOmega6Q5R51C02.ok223

def hc224 : HCert := HCert.base LibAOmega6Q5R51C02.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨30757, (some 30758), 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R51C02.ok224

def hc225 : HCert := HCert.base LibAOmega6Q5R51C03.c225
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨30759, (some 41010), 1, none⟩] hc225 = true := base_okH LibAOmega6Q5R51C03.ok225

def hc226 : HCert := HCert.base LibAOmega6Q5R51C03.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨41011, (some 41013), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R51C03.ok226

def hc227 : HCert := HCert.base LibAOmega6Q5R51C03.c227
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨41014, none, 1, none⟩] hc227 = true := base_okH LibAOmega6Q5R51C03.ok227

def hc229 : HCert := HCert.base LibAOmega6Q5R51C03.c229
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨140, none, 1, none⟩] hc229 = true := base_okH LibAOmega6Q5R51C03.ok229

def hc233 : HCert := HCert.base LibAOmega6Q5R51C03.c233
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨313, (some 315), 1, none⟩] hc233 = true := base_okH LibAOmega6Q5R51C03.ok233

def hc235 : HCert := HCert.base LibAOmega6Q5R51C03.c235
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc235 = true := base_okH LibAOmega6Q5R51C03.ok235

def hc237 : HCert := HCert.base LibAOmega6Q5R51C03.c237
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc237 = true := base_okH LibAOmega6Q5R51C03.ok237

def hc239 : HCert := HCert.base LibAOmega6Q5R51C03.c239
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, (some 1)⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc239 = true := base_okH LibAOmega6Q5R51C03.ok239

def hc241 : HCert := HCert.base LibAOmega6Q5R51C03.c241
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc241 = true := base_okH LibAOmega6Q5R51C03.ok241

def hc243 : HCert := HCert.base LibAOmega6Q5R51C03.c243
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, (some 1)⟩, ⟨316, none, 1, none⟩] hc243 = true := base_okH LibAOmega6Q5R51C03.ok243

def hc245 : HCert := HCert.base LibAOmega6Q5R51C03.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R51C03.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R51C03.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R51C03.ok247

def hc249 : HCert := HCert.base LibAOmega6Q5R51C03.c249
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc249 = true := base_okH LibAOmega6Q5R51C03.ok249

def hc251 : HCert := HCert.base LibAOmega6Q5R51C03.c251
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc251 = true := base_okH LibAOmega6Q5R51C03.ok251

def hc253 : HCert := HCert.base LibAOmega6Q5R51C03.c253
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc253 = true := base_okH LibAOmega6Q5R51C03.ok253

def hc255 : HCert := HCert.base LibAOmega6Q5R51C03.c255
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc255 = true := base_okH LibAOmega6Q5R51C03.ok255

def hc257 : HCert := HCert.base LibAOmega6Q5R51C03.c257
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, (some 2)⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc257 = true := base_okH LibAOmega6Q5R51C03.ok257

def hc259 : HCert := HCert.base LibAOmega6Q5R51C03.c259
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, (some 3)⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q5R51C03.ok259

def hc261 : HCert := HCert.base LibAOmega6Q5R51C03.c261
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 2, (some 2)⟩, ⟨316, none, 1, none⟩] hc261 = true := base_okH LibAOmega6Q5R51C03.ok261

def hc263 : HCert := HCert.base LibAOmega6Q5R51C03.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 3, (some 3)⟩, ⟨316, none, 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R51C03.ok263

def hc265 : HCert := HCert.base LibAOmega6Q5R51C03.c265
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc265 = true := base_okH LibAOmega6Q5R51C03.ok265

def hc267 : HCert := HCert.base LibAOmega6Q5R51C03.c267
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc267 = true := base_okH LibAOmega6Q5R51C03.ok267

def hc269 : HCert := HCert.base LibAOmega6Q5R51C03.c269
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc269 = true := base_okH LibAOmega6Q5R51C03.ok269

def hc271 : HCert := HCert.base LibAOmega6Q5R51C03.c271
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc271 = true := base_okH LibAOmega6Q5R51C03.ok271

def hc273 : HCert := HCert.base LibAOmega6Q5R51C03.c273
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc273 = true := base_okH LibAOmega6Q5R51C03.ok273

def hc275 : HCert := HCert.base LibAOmega6Q5R51C03.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, (some 4)⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R51C03.ok275

def hc277 : HCert := HCert.base LibAOmega6Q5R51C03.c277
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, (some 5)⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc277 = true := base_okH LibAOmega6Q5R51C03.ok277

def hc279 : HCert := HCert.base LibAOmega6Q5R51C03.c279
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 4, (some 4)⟩, ⟨316, none, 1, none⟩] hc279 = true := base_okH LibAOmega6Q5R51C03.ok279

def hc281 : HCert := HCert.base LibAOmega6Q5R51C03.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, none⟩, ⟨316, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R51C03.ok281

def hc283 : HCert := HCert.base LibAOmega6Q5R51C03.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, (some 5)⟩, ⟨316, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R51C03.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R51C03.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R51C03.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R51C03.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R51C03.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R51C03.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R51C03.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R51C03.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R51C03.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R51C03.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R51C03.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R51C03.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R51C03.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R51C03.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, (some 6)⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R51C03.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R51C03.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, (some 7)⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R51C03.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R51C03.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 6, (some 6)⟩, ⟨316, none, 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R51C03.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R51C03.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 7, (some 7)⟩, ⟨316, none, 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R51C03.ok303

def hc305 : HCert := HCert.base LibAOmega6Q5R51C03.c305
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨316, (some 633), 1, none⟩] hc305 = true := base_okH LibAOmega6Q5R51C03.ok305

def hc307 : HCert := HCert.base LibAOmega6Q5R51C03.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨634, (some 639), 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R51C03.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R51C03.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨640, (some 1281), 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R51C03.ok309

def hc311 : HCert := HCert.base LibAOmega6Q5R51C03.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨1282, (some 2565), 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R51C03.ok311

def hc313 : HCert := HCert.base LibAOmega6Q5R51C03.c313
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2566, (some 2577), 1, none⟩] hc313 = true := base_okH LibAOmega6Q5R51C03.ok313

def hc315 : HCert := HCert.base LibAOmega6Q5R51C03.c315
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2578, (some 5157), 1, none⟩] hc315 = true := base_okH LibAOmega6Q5R51C03.ok315

def hc317 : HCert := HCert.base LibAOmega6Q5R51C03.c317
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5158, (some 5165), 1, none⟩] hc317 = true := base_okH LibAOmega6Q5R51C03.ok317

def hc319 : HCert := HCert.base LibAOmega6Q5R51C03.c319
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5166, (some 10333), 1, none⟩] hc319 = true := base_okH LibAOmega6Q5R51C03.ok319

def hc321 : HCert := HCert.base LibAOmega6Q5R51C03.c321
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10334, (some 10335), 1, none⟩] hc321 = true := base_okH LibAOmega6Q5R51C03.ok321

def hc325 : HCert := HCert.base LibAOmega6Q5R51C04.c325
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, (some 15499), 1, none⟩] hc325 = true := base_okH LibAOmega6Q5R51C04.ok325

def hc326 : HCert := HCert.base LibAOmega6Q5R51C05.c326
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨15500, (some 20662), 1, none⟩] hc326 = true := base_okH LibAOmega6Q5R51C05.ok326

def hc327 : HCert := HCert.base LibAOmega6Q5R51C05.c327
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨20663, (some 20673), 1, none⟩] hc327 = true := base_okH LibAOmega6Q5R51C05.ok327

def hc328 : HCert := HCert.base LibAOmega6Q5R51C05.c328
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨20674, none, 1, none⟩] hc328 = true := base_okH LibAOmega6Q5R51C05.ok328

def hc330 : HCert := HCert.base LibAOmega6Q5R51C05.c330
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨140, none, 1, none⟩] hc330 = true := base_okH LibAOmega6Q5R51C05.ok330

def hc332 : HCert := HCert.base LibAOmega6Q5R51C06.c332
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨140, none, 1, none⟩] hc332 = true := base_okH LibAOmega6Q5R51C06.ok332

def hc334 : HCert := HCert.base LibAOmega6Q5R51C06.c334
theorem hok334 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨140, none, 1, none⟩] hc334 = true := base_okH LibAOmega6Q5R51C06.ok334

def hc336 : HCert := HCert.base LibAOmega6Q5R51C06.c336
theorem hok336 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨140, none, 1, none⟩] hc336 = true := base_okH LibAOmega6Q5R51C06.ok336

def hc338 : HCert := HCert.base LibAOmega6Q5R51C06.c338
theorem hok338 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨140, none, 1, none⟩] hc338 = true := base_okH LibAOmega6Q5R51C06.ok338

def hc340 : HCert := HCert.base LibAOmega6Q5R51C06.c340
theorem hok340 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨140, none, 1, none⟩] hc340 = true := base_okH LibAOmega6Q5R51C06.ok340

def hc342 : HCert := HCert.base LibAOmega6Q5R51C06.c342
theorem hok342 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨140, none, 1, none⟩] hc342 = true := base_okH LibAOmega6Q5R51C06.ok342

def hc344 : HCert := HCert.base LibAOmega6Q5R51C07.c344
theorem hok344 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨140, none, 1, none⟩] hc344 = true := base_okH LibAOmega6Q5R51C07.ok344

def hc346 : HCert := HCert.base LibAOmega6Q5R51C07.c346
theorem hok346 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨140, none, 1, none⟩] hc346 = true := base_okH LibAOmega6Q5R51C07.ok346

def hc348 : HCert := HCert.base LibAOmega6Q5R51C07.c348
theorem hok348 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨140, none, 1, none⟩] hc348 = true := base_okH LibAOmega6Q5R51C07.ok348

def hc349 : HCert := HCert.base LibAOmega6Q5R51C08.c349
theorem hok349 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨349, none, 1, none⟩, ⟨140, none, 1, none⟩] hc349 = true := base_okH LibAOmega6Q5R51C08.ok349

def hc116 : HCert := HCert.hole
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨307, none, 1, none⟩] hc116 = true := hole_okH (by decide)

def hc115 : HCert := HCert.tight 4 hc116
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨140, none, 1, none⟩] hc115 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc116 (by decide) hok116

def hc221 : HCert := HCert.splitP 5 25631 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 30756), 1, none⟩] hc221 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 30756), 1, none⟩] 5 25631 hc222 hc223 (by decide) hok222 hok223

def hc220 : HCert := HCert.splitP 5 30756 hc221 hc224
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 30758), 1, none⟩] hc220 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 30758), 1, none⟩] 5 30756 hc221 hc224 (by decide) hok221 hok224

def hc219 : HCert := HCert.splitP 5 30758 hc220 hc225
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 41010), 1, none⟩] hc219 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 41010), 1, none⟩] 5 30758 hc220 hc225 (by decide) hok220 hok225

def hc218 : HCert := HCert.splitP 5 41010 hc219 hc226
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 41013), 1, none⟩] hc218 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, (some 41013), 1, none⟩] 5 41010 hc219 hc226 (by decide) hok219 hok226

def hc217 : HCert := HCert.splitP 5 41013 hc218 hc227
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, none, 1, none⟩] hc217 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20506, none, 1, none⟩] 5 41013 hc218 hc227 (by decide) hok218 hok227

def hc215 : HCert := HCert.splitP 5 20505 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20486, none, 1, none⟩] hc215 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨20486, none, 1, none⟩] 5 20505 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitP 5 20485 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10242, none, 1, none⟩] hc213 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10242, none, 1, none⟩] 5 20485 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitP 5 10241 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10238, none, 1, none⟩] hc211 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨10238, none, 1, none⟩] 5 10241 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitP 5 10237 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5118, none, 1, none⟩] hc209 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5118, none, 1, none⟩] 5 10237 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitP 5 5117 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5114, none, 1, none⟩] hc207 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨5114, none, 1, none⟩] 5 5117 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitP 5 5113 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2556, none, 1, none⟩] hc205 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2556, none, 1, none⟩] 5 5113 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitP 5 2555 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2554, none, 1, none⟩] hc203 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨2554, none, 1, none⟩] 5 2555 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitP 5 2553 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1276, none, 1, none⟩] hc201 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1276, none, 1, none⟩] 5 2553 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitP 5 1275 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1262, none, 1, none⟩] hc199 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨1262, none, 1, none⟩] 5 1275 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitP 5 1261 hc198 hc199
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨630, none, 1, none⟩] hc197 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨630, none, 1, none⟩] 5 1261 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitP 5 629 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨626, none, 1, none⟩] hc195 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨626, none, 1, none⟩] 5 629 hc196 hc197 (by decide) hok196 hok197

def hc193 : HCert := HCert.splitP 5 625 hc194 hc195
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨312, none, 1, none⟩] hc193 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 8, none⟩, ⟨312, none, 1, none⟩] 5 625 hc194 hc195 (by decide) hok194 hok195

def hc191 : HCert := HCert.splitE 4 7 hc192 hc193
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 7, none⟩, ⟨312, none, 1, none⟩] hc191 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 7, none⟩, ⟨312, none, 1, none⟩] 4 7 hc192 hc193 (by decide) hok192 hok193

def hc189 : HCert := HCert.splitE 4 6 hc190 hc191
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc189 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 4 6 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitE 3 7 hc188 hc189
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc187 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 3 7 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitE 3 6 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc185 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 3 6 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitE 2 7 hc184 hc185
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc183 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 2 7 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitE 2 6 hc182 hc183
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc181 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 2 6 hc182 hc183 (by decide) hok182 hok183

def hc179 : HCert := HCert.splitE 1 7 hc180 hc181
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc179 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 1 7 hc180 hc181 (by decide) hok180 hok181

def hc177 : HCert := HCert.splitE 1 6 hc178 hc179
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc177 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 1 6 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitE 0 7 hc176 hc177
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc175 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 0 7 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitE 0 6 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc173 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 0 6 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitE 1 5 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] hc171 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 6, none⟩, ⟨312, none, 1, none⟩] 1 5 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitE 4 5 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 5, none⟩, ⟨312, none, 1, none⟩] hc169 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 5, none⟩, ⟨312, none, 1, none⟩] 4 5 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitE 4 4 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc167 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 4 4 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitE 3 5 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc165 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 3 5 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitE 3 4 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc163 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 3 4 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitE 2 5 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc161 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 2 5 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitE 2 4 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc159 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 2 4 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitE 1 4 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc157 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 1 4 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitE 0 5 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc155 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 0 5 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitE 0 4 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] hc153 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 4, none⟩, ⟨312, none, 1, none⟩] 0 4 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitE 4 3 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 3, none⟩, ⟨312, none, 1, none⟩] hc151 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 3, none⟩, ⟨312, none, 1, none⟩] 4 3 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitE 4 2 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc149 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 4 2 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitE 3 3 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc147 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 3 3 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitE 3 2 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc145 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 3 2 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitE 2 3 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc143 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 2 3 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitE 2 2 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc141 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 2 2 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitE 1 3 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc139 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 1 3 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitE 1 2 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc137 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 1 2 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitE 0 3 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc135 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 0 3 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitE 0 2 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc133 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 0 2 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitE 1 1 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] hc131 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 2, none⟩, ⟨312, none, 1, none⟩] 1 1 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitE 4 1 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc129 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] 4 1 hc130 hc131 (by decide) hok130 hok131

def hc127 : HCert := HCert.splitE 3 1 hc128 hc129
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc127 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] 3 1 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitE 2 1 hc126 hc127
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc125 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] 2 1 hc126 hc127 (by decide) hok126 hok127

def hc123 : HCert := HCert.splitE 0 1 hc124 hc125
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] hc123 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨312, none, 1, none⟩] 0 1 hc124 hc125 (by decide) hok124 hok125

def hc121 : HCert := HCert.splitP 5 311 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨311, none, 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨311, none, 1, none⟩] 5 311 hc122 hc123 (by decide) hok122 hok123

def hc120 : HCert := HCert.tight 4 hc121
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨140, none, 1, none⟩] hc120 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc121 (by decide) hok121

def hc324 : HCert := HCert.splitP 5 15499 hc325 hc326
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, (some 20662), 1, none⟩] hc324 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, (some 20662), 1, none⟩] 5 15499 hc325 hc326 (by decide) hok325 hok326

def hc323 : HCert := HCert.splitP 5 20662 hc324 hc327
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, (some 20673), 1, none⟩] hc323 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, (some 20673), 1, none⟩] 5 20662 hc324 hc327 (by decide) hok324 hok327

def hc322 : HCert := HCert.splitP 5 20673 hc323 hc328
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, none, 1, none⟩] hc322 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10336, none, 1, none⟩] 5 20673 hc323 hc328 (by decide) hok323 hok328

def hc320 : HCert := HCert.splitP 5 10335 hc321 hc322
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10334, none, 1, none⟩] hc320 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨10334, none, 1, none⟩] 5 10335 hc321 hc322 (by decide) hok321 hok322

def hc318 : HCert := HCert.splitP 5 10333 hc319 hc320
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5166, none, 1, none⟩] hc318 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5166, none, 1, none⟩] 5 10333 hc319 hc320 (by decide) hok319 hok320

def hc316 : HCert := HCert.splitP 5 5165 hc317 hc318
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5158, none, 1, none⟩] hc316 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨5158, none, 1, none⟩] 5 5165 hc317 hc318 (by decide) hok317 hok318

def hc314 : HCert := HCert.splitP 5 5157 hc315 hc316
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2578, none, 1, none⟩] hc314 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2578, none, 1, none⟩] 5 5157 hc315 hc316 (by decide) hok315 hok316

def hc312 : HCert := HCert.splitP 5 2577 hc313 hc314
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2566, none, 1, none⟩] hc312 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨2566, none, 1, none⟩] 5 2577 hc313 hc314 (by decide) hok313 hok314

def hc310 : HCert := HCert.splitP 5 2565 hc311 hc312
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨1282, none, 1, none⟩] hc310 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨1282, none, 1, none⟩] 5 2565 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitP 5 1281 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨640, none, 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨640, none, 1, none⟩] 5 1281 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 5 639 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨634, none, 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨634, none, 1, none⟩] 5 639 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitP 5 633 hc305 hc306
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨316, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 8, none⟩, ⟨316, none, 1, none⟩] 5 633 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitE 4 7 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 7, none⟩, ⟨316, none, 1, none⟩] hc302 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 7, none⟩, ⟨316, none, 1, none⟩] 4 7 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitE 4 6 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc300 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 4 6 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitE 3 7 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc298 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 3 7 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitE 3 6 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc296 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 3 6 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitE 2 7 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc294 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 2 7 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitE 2 6 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc292 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 2 6 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitE 1 7 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc290 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 1 7 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitE 1 6 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc288 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 1 6 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitE 0 7 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc286 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 0 7 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitE 0 6 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] hc284 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 6, none⟩, ⟨316, none, 1, none⟩] 0 6 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitE 4 5 hc283 hc284
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, none⟩, ⟨316, none, 1, none⟩] hc282 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, none⟩, ⟨316, none, 1, none⟩] 4 5 hc283 hc284 (by decide) hok283 hok284

def hc280 : HCert := HCert.splitE 1 5 hc281 hc282
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, none⟩, ⟨316, none, 1, none⟩] hc280 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 5, none⟩, ⟨316, none, 1, none⟩] 1 5 hc281 hc282 (by decide) hok281 hok282

def hc278 : HCert := HCert.splitE 4 4 hc279 hc280
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc278 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 4 4 hc279 hc280 (by decide) hok279 hok280

def hc276 : HCert := HCert.splitE 3 5 hc277 hc278
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc276 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 3 5 hc277 hc278 (by decide) hok277 hok278

def hc274 : HCert := HCert.splitE 3 4 hc275 hc276
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc274 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 3 4 hc275 hc276 (by decide) hok275 hok276

def hc272 : HCert := HCert.splitE 2 5 hc273 hc274
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc272 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 2 5 hc273 hc274 (by decide) hok273 hok274

def hc270 : HCert := HCert.splitE 2 4 hc271 hc272
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc270 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 2 4 hc271 hc272 (by decide) hok271 hok272

def hc268 : HCert := HCert.splitE 1 4 hc269 hc270
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc268 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 1 4 hc269 hc270 (by decide) hok269 hok270

def hc266 : HCert := HCert.splitE 0 5 hc267 hc268
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc266 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 0 5 hc267 hc268 (by decide) hok267 hok268

def hc264 : HCert := HCert.splitE 0 4 hc265 hc266
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] hc264 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 4, none⟩, ⟨316, none, 1, none⟩] 0 4 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitE 4 3 hc263 hc264
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 3, none⟩, ⟨316, none, 1, none⟩] hc262 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 3, none⟩, ⟨316, none, 1, none⟩] 4 3 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitE 4 2 hc261 hc262
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc260 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 4 2 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitE 3 3 hc259 hc260
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc258 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 3 3 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitE 3 2 hc257 hc258
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc256 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 3 2 hc257 hc258 (by decide) hok257 hok258

def hc254 : HCert := HCert.splitE 2 3 hc255 hc256
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc254 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 2 3 hc255 hc256 (by decide) hok255 hok256

def hc252 : HCert := HCert.splitE 2 2 hc253 hc254
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc252 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 2 2 hc253 hc254 (by decide) hok253 hok254

def hc250 : HCert := HCert.splitE 1 3 hc251 hc252
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc250 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 1 3 hc251 hc252 (by decide) hok251 hok252

def hc248 : HCert := HCert.splitE 1 2 hc249 hc250
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc248 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 1 2 hc249 hc250 (by decide) hok249 hok250

def hc246 : HCert := HCert.splitE 0 3 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc246 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 0 3 hc247 hc248 (by decide) hok247 hok248

def hc244 : HCert := HCert.splitE 0 2 hc245 hc246
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] hc244 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 2, none⟩, ⟨316, none, 1, none⟩] 0 2 hc245 hc246 (by decide) hok245 hok246

def hc242 : HCert := HCert.splitE 4 1 hc243 hc244
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc242 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] 4 1 hc243 hc244 (by decide) hok243 hok244

def hc240 : HCert := HCert.splitE 1 1 hc241 hc242
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc240 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] 1 1 hc241 hc242 (by decide) hok241 hok242

def hc238 : HCert := HCert.splitE 3 1 hc239 hc240
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc238 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] 3 1 hc239 hc240 (by decide) hok239 hok240

def hc236 : HCert := HCert.splitE 2 1 hc237 hc238
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc236 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] 2 1 hc237 hc238 (by decide) hok237 hok238

def hc234 : HCert := HCert.splitE 0 1 hc235 hc236
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] hc234 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨316, none, 1, none⟩] 0 1 hc235 hc236 (by decide) hok235 hok236

def hc232 : HCert := HCert.splitP 5 315 hc233 hc234
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨313, none, 1, none⟩] hc232 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨313, none, 1, none⟩] 5 315 hc233 hc234 (by decide) hok233 hok234

def hc231 : HCert := HCert.tight 4 hc232
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨140, none, 1, none⟩] hc231 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc232 (by decide) hok232

def hc347 : HCert := HCert.splitP 4 348 hc348 hc349
theorem hok347 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, none, 1, none⟩, ⟨140, none, 1, none⟩] hc347 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 348 hc348 hc349 (by decide) hok348 hok349

def hc345 : HCert := HCert.splitP 4 347 hc346 hc347
theorem hok345 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, none, 1, none⟩, ⟨140, none, 1, none⟩] hc345 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 347 hc346 hc347 (by decide) hok346 hok347

def hc343 : HCert := HCert.splitP 4 346 hc344 hc345
theorem hok343 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, none, 1, none⟩, ⟨140, none, 1, none⟩] hc343 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 346 hc344 hc345 (by decide) hok344 hok345

def hc341 : HCert := HCert.splitP 4 345 hc342 hc343
theorem hok341 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, none, 1, none⟩, ⟨140, none, 1, none⟩] hc341 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 345 hc342 hc343 (by decide) hok342 hok343

def hc339 : HCert := HCert.splitP 4 336 hc340 hc341
theorem hok339 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, none, 1, none⟩, ⟨140, none, 1, none⟩] hc339 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 336 hc340 hc341 (by decide) hok340 hok341

def hc337 : HCert := HCert.splitP 4 335 hc338 hc339
theorem hok337 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, none, 1, none⟩, ⟨140, none, 1, none⟩] hc337 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 335 hc338 hc339 (by decide) hok338 hok339

def hc335 : HCert := HCert.splitP 4 330 hc336 hc337
theorem hok335 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, none, 1, none⟩, ⟨140, none, 1, none⟩] hc335 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 330 hc336 hc337 (by decide) hok336 hok337

def hc333 : HCert := HCert.splitP 4 329 hc334 hc335
theorem hok333 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, none, 1, none⟩, ⟨140, none, 1, none⟩] hc333 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 329 hc334 hc335 (by decide) hok334 hok335

def hc331 : HCert := HCert.splitP 4 316 hc332 hc333
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, none, 1, none⟩, ⟨140, none, 1, none⟩] hc331 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 316 hc332 hc333 (by decide) hok332 hok333

def hc329 : HCert := HCert.splitP 4 315 hc330 hc331
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, none, 1, none⟩, ⟨140, none, 1, none⟩] hc329 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 315 hc330 hc331 (by decide) hok330 hok331

def hc230 : HCert := HCert.splitP 4 312 hc231 hc329
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, none, 1, none⟩, ⟨140, none, 1, none⟩] hc230 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 312 hc231 hc329 (by decide) hok231 hok329

def hc228 : HCert := HCert.splitP 4 311 hc229 hc230
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, none, 1, none⟩, ⟨140, none, 1, none⟩] hc228 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 311 hc229 hc230 (by decide) hok229 hok230

def hc119 : HCert := HCert.splitP 4 310 hc120 hc228
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, none, 1, none⟩, ⟨140, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 310 hc120 hc228 (by decide) hok120 hok228

def hc117 : HCert := HCert.splitP 4 309 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, none, 1, none⟩, ⟨140, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 309 hc118 hc119 (by decide) hok118 hok119

def hc114 : HCert := HCert.splitP 4 306 hc115 hc117
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, none, 1, none⟩, ⟨140, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 306 hc115 hc117 (by decide) hok115 hok117

def hc112 : HCert := HCert.splitP 4 305 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, none, 1, none⟩, ⟨140, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 305 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 292 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, none, 1, none⟩, ⟨140, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 292 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 291 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, none, 1, none⟩, ⟨140, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 291 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 282 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, none, 1, none⟩, ⟨140, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 282 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 281 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, none, 1, none⟩, ⟨140, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 281 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 280 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, none, 1, none⟩, ⟨140, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 280 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 279 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, none, 1, none⟩, ⟨140, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 279 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 276 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, none, 1, none⟩, ⟨140, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 276 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 275 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, none, 1, none⟩, ⟨140, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 275 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 270 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, none, 1, none⟩, ⟨140, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 270 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 269 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, none, 1, none⟩, ⟨140, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 269 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 268 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, none, 1, none⟩, ⟨140, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 268 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 267 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, none, 1, none⟩, ⟨140, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 267 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 262 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, none, 1, none⟩, ⟨140, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 262 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 261 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, none, 1, none⟩, ⟨140, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 261 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 256 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, none, 1, none⟩, ⟨140, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 256 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 255 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, none, 1, none⟩, ⟨140, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 255 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 250 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, none, 1, none⟩, ⟨140, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 250 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 249 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, none, 1, none⟩, ⟨140, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 249 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 240 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, none, 1, none⟩, ⟨140, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 240 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 239 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, none, 1, none⟩, ⟨140, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 239 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 238 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, none, 1, none⟩, ⟨140, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 238 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 237 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, none, 1, none⟩, ⟨140, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 237 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 232 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, none, 1, none⟩, ⟨140, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 232 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 231 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, none, 1, none⟩, ⟨140, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 231 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 228 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, none, 1, none⟩, ⟨140, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 228 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 227 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, none, 1, none⟩, ⟨140, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 227 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 226 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, none, 1, none⟩, ⟨140, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 226 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 225 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, none, 1, none⟩, ⟨140, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 225 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 222 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, none, 1, none⟩, ⟨140, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 222 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 221 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, none, 1, none⟩, ⟨140, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 221 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 210 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, none, 1, none⟩, ⟨140, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 210 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 209 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, none, 1, none⟩, ⟨140, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 209 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 198 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, none, 1, none⟩, ⟨140, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 198 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 197 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, none, 1, none⟩, ⟨140, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 197 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 196 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, none, 1, none⟩, ⟨140, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 196 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 195 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, none, 1, none⟩, ⟨140, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 195 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 192 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, none, 1, none⟩, ⟨140, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 192 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 191 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, none, 1, none⟩, ⟨140, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 191 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 190 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, none, 1, none⟩, ⟨140, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 190 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 189 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, none, 1, none⟩, ⟨140, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 189 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 180 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, none, 1, none⟩, ⟨140, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 180 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 179 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, none, 1, none⟩, ⟨140, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 179 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 178 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, none, 1, none⟩, ⟨140, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 178 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 177 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, none, 1, none⟩, ⟨140, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 177 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 172 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, none, 1, none⟩, ⟨140, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 172 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 171 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, none, 1, none⟩, ⟨140, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 171 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 166 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, none, 1, none⟩, ⟨140, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 166 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 165 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, none, 1, none⟩, ⟨140, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 165 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 162 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, none, 1, none⟩, ⟨140, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 162 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 161 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, none, 1, none⟩, ⟨140, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 161 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 156 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, none, 1, none⟩, ⟨140, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 156 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 155 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, none, 1, none⟩, ⟨140, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 155 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 150 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, none, 1, none⟩, ⟨140, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 150 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 149 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, none, 1, none⟩, ⟨140, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 149 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 148 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩, ⟨140, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 148 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 147 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 147 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R51Box

#print axioms LibAOmega6Q5R51Box.cert_ok

#print axioms LibAOmega6Q5R51Box.hok1
#print axioms LibAOmega6Q5R51Box.hok3
#print axioms LibAOmega6Q5R51Box.hok5
#print axioms LibAOmega6Q5R51Box.hok7
#print axioms LibAOmega6Q5R51Box.hok9
#print axioms LibAOmega6Q5R51Box.hok11
#print axioms LibAOmega6Q5R51Box.hok13
#print axioms LibAOmega6Q5R51Box.hok15
#print axioms LibAOmega6Q5R51Box.hok17
#print axioms LibAOmega6Q5R51Box.hok19
#print axioms LibAOmega6Q5R51Box.hok21
#print axioms LibAOmega6Q5R51Box.hok23
#print axioms LibAOmega6Q5R51Box.hok25
#print axioms LibAOmega6Q5R51Box.hok27
#print axioms LibAOmega6Q5R51Box.hok29
#print axioms LibAOmega6Q5R51Box.hok31
#print axioms LibAOmega6Q5R51Box.hok33
#print axioms LibAOmega6Q5R51Box.hok35
#print axioms LibAOmega6Q5R51Box.hok37
#print axioms LibAOmega6Q5R51Box.hok39
#print axioms LibAOmega6Q5R51Box.hok41
#print axioms LibAOmega6Q5R51Box.hok43
#print axioms LibAOmega6Q5R51Box.hok45
#print axioms LibAOmega6Q5R51Box.hok47
#print axioms LibAOmega6Q5R51Box.hok49
#print axioms LibAOmega6Q5R51Box.hok51
#print axioms LibAOmega6Q5R51Box.hok53
#print axioms LibAOmega6Q5R51Box.hok55
#print axioms LibAOmega6Q5R51Box.hok57
#print axioms LibAOmega6Q5R51Box.hok59
#print axioms LibAOmega6Q5R51Box.hok61
#print axioms LibAOmega6Q5R51Box.hok63
#print axioms LibAOmega6Q5R51Box.hok65
#print axioms LibAOmega6Q5R51Box.hok67
#print axioms LibAOmega6Q5R51Box.hok69
#print axioms LibAOmega6Q5R51Box.hok71
#print axioms LibAOmega6Q5R51Box.hok73
#print axioms LibAOmega6Q5R51Box.hok75
#print axioms LibAOmega6Q5R51Box.hok77
#print axioms LibAOmega6Q5R51Box.hok79
#print axioms LibAOmega6Q5R51Box.hok81
#print axioms LibAOmega6Q5R51Box.hok83
#print axioms LibAOmega6Q5R51Box.hok85
#print axioms LibAOmega6Q5R51Box.hok87
#print axioms LibAOmega6Q5R51Box.hok89
#print axioms LibAOmega6Q5R51Box.hok91
#print axioms LibAOmega6Q5R51Box.hok93
#print axioms LibAOmega6Q5R51Box.hok95
#print axioms LibAOmega6Q5R51Box.hok97
#print axioms LibAOmega6Q5R51Box.hok99
#print axioms LibAOmega6Q5R51Box.hok101
#print axioms LibAOmega6Q5R51Box.hok103
#print axioms LibAOmega6Q5R51Box.hok105
#print axioms LibAOmega6Q5R51Box.hok107
#print axioms LibAOmega6Q5R51Box.hok109
#print axioms LibAOmega6Q5R51Box.hok111
#print axioms LibAOmega6Q5R51Box.hok113
#print axioms LibAOmega6Q5R51Box.hok118
#print axioms LibAOmega6Q5R51Box.hok122
#print axioms LibAOmega6Q5R51Box.hok124
#print axioms LibAOmega6Q5R51Box.hok126
#print axioms LibAOmega6Q5R51Box.hok128
#print axioms LibAOmega6Q5R51Box.hok130
#print axioms LibAOmega6Q5R51Box.hok132
#print axioms LibAOmega6Q5R51Box.hok134
#print axioms LibAOmega6Q5R51Box.hok136
#print axioms LibAOmega6Q5R51Box.hok138
#print axioms LibAOmega6Q5R51Box.hok140
#print axioms LibAOmega6Q5R51Box.hok142
#print axioms LibAOmega6Q5R51Box.hok144
#print axioms LibAOmega6Q5R51Box.hok146
#print axioms LibAOmega6Q5R51Box.hok148
#print axioms LibAOmega6Q5R51Box.hok150
#print axioms LibAOmega6Q5R51Box.hok152
#print axioms LibAOmega6Q5R51Box.hok154
#print axioms LibAOmega6Q5R51Box.hok156
#print axioms LibAOmega6Q5R51Box.hok158
#print axioms LibAOmega6Q5R51Box.hok160
#print axioms LibAOmega6Q5R51Box.hok162
#print axioms LibAOmega6Q5R51Box.hok164
#print axioms LibAOmega6Q5R51Box.hok166
#print axioms LibAOmega6Q5R51Box.hok168
#print axioms LibAOmega6Q5R51Box.hok170
#print axioms LibAOmega6Q5R51Box.hok172
#print axioms LibAOmega6Q5R51Box.hok174
#print axioms LibAOmega6Q5R51Box.hok176
#print axioms LibAOmega6Q5R51Box.hok178
#print axioms LibAOmega6Q5R51Box.hok180
#print axioms LibAOmega6Q5R51Box.hok182
#print axioms LibAOmega6Q5R51Box.hok184
#print axioms LibAOmega6Q5R51Box.hok186
#print axioms LibAOmega6Q5R51Box.hok188
#print axioms LibAOmega6Q5R51Box.hok190
#print axioms LibAOmega6Q5R51Box.hok192
#print axioms LibAOmega6Q5R51Box.hok194
#print axioms LibAOmega6Q5R51Box.hok196
#print axioms LibAOmega6Q5R51Box.hok198
#print axioms LibAOmega6Q5R51Box.hok200
#print axioms LibAOmega6Q5R51Box.hok202
#print axioms LibAOmega6Q5R51Box.hok204
#print axioms LibAOmega6Q5R51Box.hok206
#print axioms LibAOmega6Q5R51Box.hok208
#print axioms LibAOmega6Q5R51Box.hok210
#print axioms LibAOmega6Q5R51Box.hok212
#print axioms LibAOmega6Q5R51Box.hok214
#print axioms LibAOmega6Q5R51Box.hok216
#print axioms LibAOmega6Q5R51Box.hok222
#print axioms LibAOmega6Q5R51Box.hok223
#print axioms LibAOmega6Q5R51Box.hok224
#print axioms LibAOmega6Q5R51Box.hok225
#print axioms LibAOmega6Q5R51Box.hok226
#print axioms LibAOmega6Q5R51Box.hok227
#print axioms LibAOmega6Q5R51Box.hok229
#print axioms LibAOmega6Q5R51Box.hok233
#print axioms LibAOmega6Q5R51Box.hok235
#print axioms LibAOmega6Q5R51Box.hok237
#print axioms LibAOmega6Q5R51Box.hok239
#print axioms LibAOmega6Q5R51Box.hok241
#print axioms LibAOmega6Q5R51Box.hok243
#print axioms LibAOmega6Q5R51Box.hok245
#print axioms LibAOmega6Q5R51Box.hok247
#print axioms LibAOmega6Q5R51Box.hok249
#print axioms LibAOmega6Q5R51Box.hok251
#print axioms LibAOmega6Q5R51Box.hok253
#print axioms LibAOmega6Q5R51Box.hok255
#print axioms LibAOmega6Q5R51Box.hok257
#print axioms LibAOmega6Q5R51Box.hok259
#print axioms LibAOmega6Q5R51Box.hok261
#print axioms LibAOmega6Q5R51Box.hok263
#print axioms LibAOmega6Q5R51Box.hok265
#print axioms LibAOmega6Q5R51Box.hok267
#print axioms LibAOmega6Q5R51Box.hok269
#print axioms LibAOmega6Q5R51Box.hok271
#print axioms LibAOmega6Q5R51Box.hok273
#print axioms LibAOmega6Q5R51Box.hok275
#print axioms LibAOmega6Q5R51Box.hok277
#print axioms LibAOmega6Q5R51Box.hok279
#print axioms LibAOmega6Q5R51Box.hok281
#print axioms LibAOmega6Q5R51Box.hok283
#print axioms LibAOmega6Q5R51Box.hok285
#print axioms LibAOmega6Q5R51Box.hok287
#print axioms LibAOmega6Q5R51Box.hok289
#print axioms LibAOmega6Q5R51Box.hok291
#print axioms LibAOmega6Q5R51Box.hok293
#print axioms LibAOmega6Q5R51Box.hok295
#print axioms LibAOmega6Q5R51Box.hok297
#print axioms LibAOmega6Q5R51Box.hok299
#print axioms LibAOmega6Q5R51Box.hok301
#print axioms LibAOmega6Q5R51Box.hok303
#print axioms LibAOmega6Q5R51Box.hok305
#print axioms LibAOmega6Q5R51Box.hok307
#print axioms LibAOmega6Q5R51Box.hok309
#print axioms LibAOmega6Q5R51Box.hok311
#print axioms LibAOmega6Q5R51Box.hok313
#print axioms LibAOmega6Q5R51Box.hok315
#print axioms LibAOmega6Q5R51Box.hok317
#print axioms LibAOmega6Q5R51Box.hok319
#print axioms LibAOmega6Q5R51Box.hok321
#print axioms LibAOmega6Q5R51Box.hok325
#print axioms LibAOmega6Q5R51Box.hok326
#print axioms LibAOmega6Q5R51Box.hok327
#print axioms LibAOmega6Q5R51Box.hok328
#print axioms LibAOmega6Q5R51Box.hok330
#print axioms LibAOmega6Q5R51Box.hok332
#print axioms LibAOmega6Q5R51Box.hok334
#print axioms LibAOmega6Q5R51Box.hok336
#print axioms LibAOmega6Q5R51Box.hok338
#print axioms LibAOmega6Q5R51Box.hok340
#print axioms LibAOmega6Q5R51Box.hok342
#print axioms LibAOmega6Q5R51Box.hok344
#print axioms LibAOmega6Q5R51Box.hok346
#print axioms LibAOmega6Q5R51Box.hok348
#print axioms LibAOmega6Q5R51Box.hok349
#print axioms LibAOmega6Q5R51Box.hok116
#print axioms LibAOmega6Q5R51Box.hok115
#print axioms LibAOmega6Q5R51Box.hok221
#print axioms LibAOmega6Q5R51Box.hok220
#print axioms LibAOmega6Q5R51Box.hok219
#print axioms LibAOmega6Q5R51Box.hok218
#print axioms LibAOmega6Q5R51Box.hok217
#print axioms LibAOmega6Q5R51Box.hok215
#print axioms LibAOmega6Q5R51Box.hok213
#print axioms LibAOmega6Q5R51Box.hok211
#print axioms LibAOmega6Q5R51Box.hok209
#print axioms LibAOmega6Q5R51Box.hok207
#print axioms LibAOmega6Q5R51Box.hok205
#print axioms LibAOmega6Q5R51Box.hok203
#print axioms LibAOmega6Q5R51Box.hok201
#print axioms LibAOmega6Q5R51Box.hok199
#print axioms LibAOmega6Q5R51Box.hok197
#print axioms LibAOmega6Q5R51Box.hok195
#print axioms LibAOmega6Q5R51Box.hok193
#print axioms LibAOmega6Q5R51Box.hok191
#print axioms LibAOmega6Q5R51Box.hok189
#print axioms LibAOmega6Q5R51Box.hok187
#print axioms LibAOmega6Q5R51Box.hok185
#print axioms LibAOmega6Q5R51Box.hok183
#print axioms LibAOmega6Q5R51Box.hok181
#print axioms LibAOmega6Q5R51Box.hok179
#print axioms LibAOmega6Q5R51Box.hok177
#print axioms LibAOmega6Q5R51Box.hok175
#print axioms LibAOmega6Q5R51Box.hok173
#print axioms LibAOmega6Q5R51Box.hok171
#print axioms LibAOmega6Q5R51Box.hok169
#print axioms LibAOmega6Q5R51Box.hok167
#print axioms LibAOmega6Q5R51Box.hok165
#print axioms LibAOmega6Q5R51Box.hok163
#print axioms LibAOmega6Q5R51Box.hok161
#print axioms LibAOmega6Q5R51Box.hok159
#print axioms LibAOmega6Q5R51Box.hok157
#print axioms LibAOmega6Q5R51Box.hok155
#print axioms LibAOmega6Q5R51Box.hok153
#print axioms LibAOmega6Q5R51Box.hok151
#print axioms LibAOmega6Q5R51Box.hok149
#print axioms LibAOmega6Q5R51Box.hok147
#print axioms LibAOmega6Q5R51Box.hok145
#print axioms LibAOmega6Q5R51Box.hok143
#print axioms LibAOmega6Q5R51Box.hok141
#print axioms LibAOmega6Q5R51Box.hok139
#print axioms LibAOmega6Q5R51Box.hok137
#print axioms LibAOmega6Q5R51Box.hok135
#print axioms LibAOmega6Q5R51Box.hok133
#print axioms LibAOmega6Q5R51Box.hok131
#print axioms LibAOmega6Q5R51Box.hok129
#print axioms LibAOmega6Q5R51Box.hok127
#print axioms LibAOmega6Q5R51Box.hok125
#print axioms LibAOmega6Q5R51Box.hok123
#print axioms LibAOmega6Q5R51Box.hok121
#print axioms LibAOmega6Q5R51Box.hok120
#print axioms LibAOmega6Q5R51Box.hok324
#print axioms LibAOmega6Q5R51Box.hok323
#print axioms LibAOmega6Q5R51Box.hok322
#print axioms LibAOmega6Q5R51Box.hok320
#print axioms LibAOmega6Q5R51Box.hok318
#print axioms LibAOmega6Q5R51Box.hok316
#print axioms LibAOmega6Q5R51Box.hok314
#print axioms LibAOmega6Q5R51Box.hok312
#print axioms LibAOmega6Q5R51Box.hok310
#print axioms LibAOmega6Q5R51Box.hok308
#print axioms LibAOmega6Q5R51Box.hok306
#print axioms LibAOmega6Q5R51Box.hok304
#print axioms LibAOmega6Q5R51Box.hok302
#print axioms LibAOmega6Q5R51Box.hok300
#print axioms LibAOmega6Q5R51Box.hok298
#print axioms LibAOmega6Q5R51Box.hok296
#print axioms LibAOmega6Q5R51Box.hok294
#print axioms LibAOmega6Q5R51Box.hok292
#print axioms LibAOmega6Q5R51Box.hok290
#print axioms LibAOmega6Q5R51Box.hok288
#print axioms LibAOmega6Q5R51Box.hok286
#print axioms LibAOmega6Q5R51Box.hok284
#print axioms LibAOmega6Q5R51Box.hok282
#print axioms LibAOmega6Q5R51Box.hok280
#print axioms LibAOmega6Q5R51Box.hok278
#print axioms LibAOmega6Q5R51Box.hok276
#print axioms LibAOmega6Q5R51Box.hok274
#print axioms LibAOmega6Q5R51Box.hok272
#print axioms LibAOmega6Q5R51Box.hok270
#print axioms LibAOmega6Q5R51Box.hok268
#print axioms LibAOmega6Q5R51Box.hok266
#print axioms LibAOmega6Q5R51Box.hok264
#print axioms LibAOmega6Q5R51Box.hok262
#print axioms LibAOmega6Q5R51Box.hok260
#print axioms LibAOmega6Q5R51Box.hok258
#print axioms LibAOmega6Q5R51Box.hok256
#print axioms LibAOmega6Q5R51Box.hok254
#print axioms LibAOmega6Q5R51Box.hok252
#print axioms LibAOmega6Q5R51Box.hok250
#print axioms LibAOmega6Q5R51Box.hok248
#print axioms LibAOmega6Q5R51Box.hok246
#print axioms LibAOmega6Q5R51Box.hok244
#print axioms LibAOmega6Q5R51Box.hok242
#print axioms LibAOmega6Q5R51Box.hok240
#print axioms LibAOmega6Q5R51Box.hok238
#print axioms LibAOmega6Q5R51Box.hok236
#print axioms LibAOmega6Q5R51Box.hok234
#print axioms LibAOmega6Q5R51Box.hok232
#print axioms LibAOmega6Q5R51Box.hok231
#print axioms LibAOmega6Q5R51Box.hok347
#print axioms LibAOmega6Q5R51Box.hok345
#print axioms LibAOmega6Q5R51Box.hok343
#print axioms LibAOmega6Q5R51Box.hok341
#print axioms LibAOmega6Q5R51Box.hok339
#print axioms LibAOmega6Q5R51Box.hok337
#print axioms LibAOmega6Q5R51Box.hok335
#print axioms LibAOmega6Q5R51Box.hok333
#print axioms LibAOmega6Q5R51Box.hok331
#print axioms LibAOmega6Q5R51Box.hok329
#print axioms LibAOmega6Q5R51Box.hok230
#print axioms LibAOmega6Q5R51Box.hok228
#print axioms LibAOmega6Q5R51Box.hok119
#print axioms LibAOmega6Q5R51Box.hok117
#print axioms LibAOmega6Q5R51Box.hok114
#print axioms LibAOmega6Q5R51Box.hok112
#print axioms LibAOmega6Q5R51Box.hok110
#print axioms LibAOmega6Q5R51Box.hok108
#print axioms LibAOmega6Q5R51Box.hok106
#print axioms LibAOmega6Q5R51Box.hok104
#print axioms LibAOmega6Q5R51Box.hok102
#print axioms LibAOmega6Q5R51Box.hok100
#print axioms LibAOmega6Q5R51Box.hok98
#print axioms LibAOmega6Q5R51Box.hok96
#print axioms LibAOmega6Q5R51Box.hok94
#print axioms LibAOmega6Q5R51Box.hok92
#print axioms LibAOmega6Q5R51Box.hok90
#print axioms LibAOmega6Q5R51Box.hok88
#print axioms LibAOmega6Q5R51Box.hok86
#print axioms LibAOmega6Q5R51Box.hok84
#print axioms LibAOmega6Q5R51Box.hok82
#print axioms LibAOmega6Q5R51Box.hok80
#print axioms LibAOmega6Q5R51Box.hok78
#print axioms LibAOmega6Q5R51Box.hok76
#print axioms LibAOmega6Q5R51Box.hok74
#print axioms LibAOmega6Q5R51Box.hok72
#print axioms LibAOmega6Q5R51Box.hok70
#print axioms LibAOmega6Q5R51Box.hok68
#print axioms LibAOmega6Q5R51Box.hok66
#print axioms LibAOmega6Q5R51Box.hok64
#print axioms LibAOmega6Q5R51Box.hok62
#print axioms LibAOmega6Q5R51Box.hok60
#print axioms LibAOmega6Q5R51Box.hok58
#print axioms LibAOmega6Q5R51Box.hok56
#print axioms LibAOmega6Q5R51Box.hok54
#print axioms LibAOmega6Q5R51Box.hok52
#print axioms LibAOmega6Q5R51Box.hok50
#print axioms LibAOmega6Q5R51Box.hok48
#print axioms LibAOmega6Q5R51Box.hok46
#print axioms LibAOmega6Q5R51Box.hok44
#print axioms LibAOmega6Q5R51Box.hok42
#print axioms LibAOmega6Q5R51Box.hok40
#print axioms LibAOmega6Q5R51Box.hok38
#print axioms LibAOmega6Q5R51Box.hok36
#print axioms LibAOmega6Q5R51Box.hok34
#print axioms LibAOmega6Q5R51Box.hok32
#print axioms LibAOmega6Q5R51Box.hok30
#print axioms LibAOmega6Q5R51Box.hok28
#print axioms LibAOmega6Q5R51Box.hok26
#print axioms LibAOmega6Q5R51Box.hok24
#print axioms LibAOmega6Q5R51Box.hok22
#print axioms LibAOmega6Q5R51Box.hok20
#print axioms LibAOmega6Q5R51Box.hok18
#print axioms LibAOmega6Q5R51Box.hok16
#print axioms LibAOmega6Q5R51Box.hok14
#print axioms LibAOmega6Q5R51Box.hok12
#print axioms LibAOmega6Q5R51Box.hok10
#print axioms LibAOmega6Q5R51Box.hok8
#print axioms LibAOmega6Q5R51Box.hok6
#print axioms LibAOmega6Q5R51Box.hok4
#print axioms LibAOmega6Q5R51Box.hok2
#print axioms LibAOmega6Q5R51Box.hok0
