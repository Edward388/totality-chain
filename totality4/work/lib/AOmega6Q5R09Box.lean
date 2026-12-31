/-
  lib/AOmega6Q5R09Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R09 above the chunks (157 inner nodes, 2 holes, 153 chunks in 8 modules, 162983 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R09C00
import lib.AOmega6Q5R09C01
import lib.AOmega6Q5R09C02
import lib.AOmega6Q5R09C03
import lib.AOmega6Q5R09C04
import lib.AOmega6Q5R09C05
import lib.AOmega6Q5R09C06
import lib.AOmega6Q5R09C07

set_option maxRecDepth 100000

namespace LibAOmega6Q5R09Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R09C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨140, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R09C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R09C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨140, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R09C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R09C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨140, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R09C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R09C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R09C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R09C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨140, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R09C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R09C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨140, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R09C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R09C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨140, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R09C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R09C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨140, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R09C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R09C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨140, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R09C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R09C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨140, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R09C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R09C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨140, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R09C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R09C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨140, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R09C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R09C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨140, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R09C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R09C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨140, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R09C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R09C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨140, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R09C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R09C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨140, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R09C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R09C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨140, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R09C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R09C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨140, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R09C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R09C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨140, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R09C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R09C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨140, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R09C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R09C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨140, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R09C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R09C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨140, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R09C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R09C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨140, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R09C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R09C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨140, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R09C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R09C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨140, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R09C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R09C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨140, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R09C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R09C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨140, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R09C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R09C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨140, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R09C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R09C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨140, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R09C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R09C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨140, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R09C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R09C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨140, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R09C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R09C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨140, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R09C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R09C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨140, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R09C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R09C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨140, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R09C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R09C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨140, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R09C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R09C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨140, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R09C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R09C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨140, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R09C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R09C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨140, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R09C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R09C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨140, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R09C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R09C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨140, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R09C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R09C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨140, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R09C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R09C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨140, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R09C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R09C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨140, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R09C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R09C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨140, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R09C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R09C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨140, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R09C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R09C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨140, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R09C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R09C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨140, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R09C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R09C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨140, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R09C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R09C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨140, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R09C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R09C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨140, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R09C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R09C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨140, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R09C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R09C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨140, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R09C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R09C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨140, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R09C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R09C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨140, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R09C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R09C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨140, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R09C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R09C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨140, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R09C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R09C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨140, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R09C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R09C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨140, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R09C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R09C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨140, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R09C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R09C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨140, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R09C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R09C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨140, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R09C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R09C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨140, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R09C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R09C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨140, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R09C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R09C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨140, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R09C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R09C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨140, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R09C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R09C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨140, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R09C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R09C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨140, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R09C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R09C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨140, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R09C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R09C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨140, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R09C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R09C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨140, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R09C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R09C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨140, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R09C00.ok141

def hc146 : HCert := HCert.base LibAOmega6Q5R09C00.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨140, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R09C00.ok146

def hc151 : HCert := HCert.base LibAOmega6Q5R09C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨140, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R09C00.ok151

def hc155 : HCert := HCert.base LibAOmega6Q5R09C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨359, (some 365), 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R09C00.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R09C00.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R09C00.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R09C00.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R09C00.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R09C00.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 1, (some 1)⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R09C00.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R09C00.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 1, (some 1)⟩, ⟨366, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R09C00.ok163

def hc166 : HCert := HCert.base LibAOmega6Q5R09C00.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R09C00.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R09C00.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R09C00.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R09C00.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R09C00.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R09C00.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R09C00.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R09C00.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 2, (some 2)⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R09C00.ok174

def hc176 : HCert := HCert.base LibAOmega6Q5R09C00.c176
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 3, (some 3)⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q5R09C00.ok176

def hc178 : HCert := HCert.base LibAOmega6Q5R09C00.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 2, (some 2)⟩, ⟨366, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R09C00.ok178

def hc180 : HCert := HCert.base LibAOmega6Q5R09C00.c180
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 3, (some 3)⟩, ⟨366, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q5R09C00.ok180

def hc182 : HCert := HCert.base LibAOmega6Q5R09C00.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R09C00.ok182

def hc184 : HCert := HCert.base LibAOmega6Q5R09C00.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R09C00.ok184

def hc186 : HCert := HCert.base LibAOmega6Q5R09C00.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R09C00.ok186

def hc188 : HCert := HCert.base LibAOmega6Q5R09C00.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R09C00.ok188

def hc190 : HCert := HCert.base LibAOmega6Q5R09C00.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 4, (some 4)⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R09C00.ok190

def hc192 : HCert := HCert.base LibAOmega6Q5R09C00.c192
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 5, (some 5)⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q5R09C00.ok192

def hc195 : HCert := HCert.base LibAOmega6Q5R09C00.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R09C00.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R09C00.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R09C00.ok197

def hc199 : HCert := HCert.base LibAOmega6Q5R09C00.c199
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc199 = true := base_okH LibAOmega6Q5R09C00.ok199

def hc201 : HCert := HCert.base LibAOmega6Q5R09C00.c201
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc201 = true := base_okH LibAOmega6Q5R09C00.ok201

def hc203 : HCert := HCert.base LibAOmega6Q5R09C00.c203
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, (some 6)⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc203 = true := base_okH LibAOmega6Q5R09C00.ok203

def hc205 : HCert := HCert.base LibAOmega6Q5R09C00.c205
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, (some 7)⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc205 = true := base_okH LibAOmega6Q5R09C00.ok205

def hc207 : HCert := HCert.base LibAOmega6Q5R09C00.c207
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, (some 733), 1, none⟩] hc207 = true := base_okH LibAOmega6Q5R09C00.ok207

def hc209 : HCert := HCert.base LibAOmega6Q5R09C00.c209
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨734, (some 737), 1, none⟩] hc209 = true := base_okH LibAOmega6Q5R09C00.ok209

def hc211 : HCert := HCert.base LibAOmega6Q5R09C00.c211
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨738, (some 1477), 1, none⟩] hc211 = true := base_okH LibAOmega6Q5R09C00.ok211

def hc213 : HCert := HCert.base LibAOmega6Q5R09C00.c213
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1478, (some 1479), 1, none⟩] hc213 = true := base_okH LibAOmega6Q5R09C00.ok213

def hc215 : HCert := HCert.base LibAOmega6Q5R09C00.c215
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1480, (some 2961), 1, none⟩] hc215 = true := base_okH LibAOmega6Q5R09C00.ok215

def hc217 : HCert := HCert.base LibAOmega6Q5R09C00.c217
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨2962, (some 5925), 1, none⟩] hc217 = true := base_okH LibAOmega6Q5R09C00.ok217

def hc219 : HCert := HCert.base LibAOmega6Q5R09C00.c219
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨5926, (some 11853), 1, none⟩] hc219 = true := base_okH LibAOmega6Q5R09C00.ok219

def hc221 : HCert := HCert.base LibAOmega6Q5R09C00.c221
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11854, (some 11861), 1, none⟩] hc221 = true := base_okH LibAOmega6Q5R09C00.ok221

def hc225 : HCert := HCert.base LibAOmega6Q5R09C00.c225
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, (some 17790), 1, none⟩] hc225 = true := base_okH LibAOmega6Q5R09C00.ok225

def hc226 : HCert := HCert.base LibAOmega6Q5R09C01.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨17791, (some 23718), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R09C01.ok226

def hc227 : HCert := HCert.base LibAOmega6Q5R09C01.c227
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨23719, (some 23725), 1, none⟩] hc227 = true := base_okH LibAOmega6Q5R09C01.ok227

def hc228 : HCert := HCert.base LibAOmega6Q5R09C02.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨23726, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R09C02.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R09C02.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 5, (some 5)⟩, ⟨366, none, 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R09C02.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R09C02.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R09C02.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R09C02.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R09C02.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R09C02.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R09C02.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R09C02.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R09C02.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R09C02.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, (some 6)⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R09C02.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R09C02.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, (some 7)⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R09C02.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5R09C02.c244
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 6, (some 6)⟩, ⟨366, none, 1, none⟩] hc244 = true := base_okH LibAOmega6Q5R09C02.ok244

def hc246 : HCert := HCert.base LibAOmega6Q5R09C02.c246
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 7, (some 7)⟩, ⟨366, none, 1, none⟩] hc246 = true := base_okH LibAOmega6Q5R09C02.ok246

def hc248 : HCert := HCert.base LibAOmega6Q5R09C02.c248
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨366, (some 733), 1, none⟩] hc248 = true := base_okH LibAOmega6Q5R09C02.ok248

def hc250 : HCert := HCert.base LibAOmega6Q5R09C02.c250
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨734, (some 737), 1, none⟩] hc250 = true := base_okH LibAOmega6Q5R09C02.ok250

def hc252 : HCert := HCert.base LibAOmega6Q5R09C02.c252
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨738, (some 1477), 1, none⟩] hc252 = true := base_okH LibAOmega6Q5R09C02.ok252

def hc254 : HCert := HCert.base LibAOmega6Q5R09C02.c254
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1478, (some 1479), 1, none⟩] hc254 = true := base_okH LibAOmega6Q5R09C02.ok254

def hc256 : HCert := HCert.base LibAOmega6Q5R09C02.c256
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1480, (some 2961), 1, none⟩] hc256 = true := base_okH LibAOmega6Q5R09C02.ok256

def hc258 : HCert := HCert.base LibAOmega6Q5R09C02.c258
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨2962, (some 5925), 1, none⟩] hc258 = true := base_okH LibAOmega6Q5R09C02.ok258

def hc260 : HCert := HCert.base LibAOmega6Q5R09C02.c260
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨5926, (some 11853), 1, none⟩] hc260 = true := base_okH LibAOmega6Q5R09C02.ok260

def hc262 : HCert := HCert.base LibAOmega6Q5R09C02.c262
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11854, (some 11861), 1, none⟩] hc262 = true := base_okH LibAOmega6Q5R09C02.ok262

def hc266 : HCert := HCert.base LibAOmega6Q5R09C02.c266
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, (some 17790), 1, none⟩] hc266 = true := base_okH LibAOmega6Q5R09C02.ok266

def hc267 : HCert := HCert.base LibAOmega6Q5R09C03.c267
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨17791, (some 23718), 1, none⟩] hc267 = true := base_okH LibAOmega6Q5R09C03.ok267

def hc268 : HCert := HCert.base LibAOmega6Q5R09C03.c268
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨23719, (some 23725), 1, none⟩] hc268 = true := base_okH LibAOmega6Q5R09C03.ok268

def hc269 : HCert := HCert.base LibAOmega6Q5R09C04.c269
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨23726, none, 1, none⟩] hc269 = true := base_okH LibAOmega6Q5R09C04.ok269

def hc270 : HCert := HCert.base LibAOmega6Q5R09C04.c270
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc270 = true := base_okH LibAOmega6Q5R09C04.ok270

def hc272 : HCert := HCert.base LibAOmega6Q5R09C04.c272
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨140, none, 1, none⟩] hc272 = true := base_okH LibAOmega6Q5R09C04.ok272

def hc274 : HCert := HCert.base LibAOmega6Q5R09C04.c274
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨140, none, 1, none⟩] hc274 = true := base_okH LibAOmega6Q5R09C04.ok274

def hc276 : HCert := HCert.base LibAOmega6Q5R09C04.c276
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨140, none, 1, none⟩] hc276 = true := base_okH LibAOmega6Q5R09C04.ok276

def hc278 : HCert := HCert.base LibAOmega6Q5R09C05.c278
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨140, none, 1, none⟩] hc278 = true := base_okH LibAOmega6Q5R09C05.ok278

def hc280 : HCert := HCert.base LibAOmega6Q5R09C05.c280
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨140, none, 1, none⟩] hc280 = true := base_okH LibAOmega6Q5R09C05.ok280

def hc282 : HCert := HCert.base LibAOmega6Q5R09C05.c282
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨140, none, 1, none⟩] hc282 = true := base_okH LibAOmega6Q5R09C05.ok282

def hc284 : HCert := HCert.base LibAOmega6Q5R09C05.c284
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨140, none, 1, none⟩] hc284 = true := base_okH LibAOmega6Q5R09C05.ok284

def hc286 : HCert := HCert.base LibAOmega6Q5R09C05.c286
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨140, none, 1, none⟩] hc286 = true := base_okH LibAOmega6Q5R09C05.ok286

def hc288 : HCert := HCert.base LibAOmega6Q5R09C05.c288
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨140, none, 1, none⟩] hc288 = true := base_okH LibAOmega6Q5R09C05.ok288

def hc290 : HCert := HCert.base LibAOmega6Q5R09C05.c290
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨140, none, 1, none⟩] hc290 = true := base_okH LibAOmega6Q5R09C05.ok290

def hc292 : HCert := HCert.base LibAOmega6Q5R09C05.c292
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨140, none, 1, none⟩] hc292 = true := base_okH LibAOmega6Q5R09C05.ok292

def hc294 : HCert := HCert.base LibAOmega6Q5R09C06.c294
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨140, none, 1, none⟩] hc294 = true := base_okH LibAOmega6Q5R09C06.ok294

def hc296 : HCert := HCert.base LibAOmega6Q5R09C06.c296
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨140, none, 1, none⟩] hc296 = true := base_okH LibAOmega6Q5R09C06.ok296

def hc298 : HCert := HCert.base LibAOmega6Q5R09C06.c298
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨140, none, 1, none⟩] hc298 = true := base_okH LibAOmega6Q5R09C06.ok298

def hc300 : HCert := HCert.base LibAOmega6Q5R09C06.c300
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨140, none, 1, none⟩] hc300 = true := base_okH LibAOmega6Q5R09C06.ok300

def hc302 : HCert := HCert.base LibAOmega6Q5R09C06.c302
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨140, none, 1, none⟩] hc302 = true := base_okH LibAOmega6Q5R09C06.ok302

def hc304 : HCert := HCert.base LibAOmega6Q5R09C06.c304
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨140, none, 1, none⟩] hc304 = true := base_okH LibAOmega6Q5R09C06.ok304

def hc306 : HCert := HCert.base LibAOmega6Q5R09C06.c306
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨140, none, 1, none⟩] hc306 = true := base_okH LibAOmega6Q5R09C06.ok306

def hc308 : HCert := HCert.base LibAOmega6Q5R09C06.c308
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨140, none, 1, none⟩] hc308 = true := base_okH LibAOmega6Q5R09C06.ok308

def hc310 : HCert := HCert.base LibAOmega6Q5R09C06.c310
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨140, none, 1, none⟩] hc310 = true := base_okH LibAOmega6Q5R09C06.ok310

def hc311 : HCert := HCert.base LibAOmega6Q5R09C07.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨421, none, 1, none⟩, ⟨140, none, 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R09C07.ok311

def hc144 : HCert := HCert.hole
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨349, none, 1, none⟩] hc144 = true := hole_okH (by decide)

def hc149 : HCert := HCert.hole
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨353, none, 1, none⟩] hc149 = true := hole_okH (by decide)

def hc143 : HCert := HCert.tight 4 hc144
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨140, none, 1, none⟩] hc143 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc144 (by decide) hok144

def hc148 : HCert := HCert.tight 4 hc149
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨140, none, 1, none⟩] hc148 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc149 (by decide) hok149

def hc224 : HCert := HCert.splitP 5 17790 hc225 hc226
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, (some 23718), 1, none⟩] hc224 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, (some 23718), 1, none⟩] 5 17790 hc225 hc226 (by decide) hok225 hok226

def hc223 : HCert := HCert.splitP 5 23718 hc224 hc227
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, (some 23725), 1, none⟩] hc223 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, (some 23725), 1, none⟩] 5 23718 hc224 hc227 (by decide) hok224 hok227

def hc222 : HCert := HCert.splitP 5 23725 hc223 hc228
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, none, 1, none⟩] hc222 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11862, none, 1, none⟩] 5 23725 hc223 hc228 (by decide) hok223 hok228

def hc220 : HCert := HCert.splitP 5 11861 hc221 hc222
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11854, none, 1, none⟩] hc220 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨11854, none, 1, none⟩] 5 11861 hc221 hc222 (by decide) hok221 hok222

def hc218 : HCert := HCert.splitP 5 11853 hc219 hc220
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨5926, none, 1, none⟩] hc218 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨5926, none, 1, none⟩] 5 11853 hc219 hc220 (by decide) hok219 hok220

def hc216 : HCert := HCert.splitP 5 5925 hc217 hc218
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨2962, none, 1, none⟩] hc216 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨2962, none, 1, none⟩] 5 5925 hc217 hc218 (by decide) hok217 hok218

def hc214 : HCert := HCert.splitP 5 2961 hc215 hc216
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1480, none, 1, none⟩] hc214 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1480, none, 1, none⟩] 5 2961 hc215 hc216 (by decide) hok215 hok216

def hc212 : HCert := HCert.splitP 5 1479 hc213 hc214
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1478, none, 1, none⟩] hc212 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨1478, none, 1, none⟩] 5 1479 hc213 hc214 (by decide) hok213 hok214

def hc210 : HCert := HCert.splitP 5 1477 hc211 hc212
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨738, none, 1, none⟩] hc210 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨738, none, 1, none⟩] 5 1477 hc211 hc212 (by decide) hok211 hok212

def hc208 : HCert := HCert.splitP 5 737 hc209 hc210
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨734, none, 1, none⟩] hc208 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨734, none, 1, none⟩] 5 737 hc209 hc210 (by decide) hok209 hok210

def hc206 : HCert := HCert.splitP 5 733 hc207 hc208
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc206 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 5 733 hc207 hc208 (by decide) hok207 hok208

def hc204 : HCert := HCert.splitE 3 7 hc205 hc206
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc204 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 3 7 hc205 hc206 (by decide) hok205 hok206

def hc202 : HCert := HCert.splitE 3 6 hc203 hc204
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc202 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 3 6 hc203 hc204 (by decide) hok203 hok204

def hc200 : HCert := HCert.splitE 2 7 hc201 hc202
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc200 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 2 7 hc201 hc202 (by decide) hok201 hok202

def hc198 : HCert := HCert.splitE 2 6 hc199 hc200
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc198 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 2 6 hc199 hc200 (by decide) hok199 hok200

def hc196 : HCert := HCert.splitE 0 7 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc196 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 0 7 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitE 0 6 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] hc194 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, (some 4)⟩, ⟨366, none, 1, none⟩] 0 6 hc195 hc196 (by decide) hok195 hok196

def hc265 : HCert := HCert.splitP 5 17790 hc266 hc267
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, (some 23718), 1, none⟩] hc265 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, (some 23718), 1, none⟩] 5 17790 hc266 hc267 (by decide) hok266 hok267

def hc264 : HCert := HCert.splitP 5 23718 hc265 hc268
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, (some 23725), 1, none⟩] hc264 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, (some 23725), 1, none⟩] 5 23718 hc265 hc268 (by decide) hok265 hok268

def hc263 : HCert := HCert.splitP 5 23725 hc264 hc269
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, none, 1, none⟩] hc263 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11862, none, 1, none⟩] 5 23725 hc264 hc269 (by decide) hok264 hok269

def hc261 : HCert := HCert.splitP 5 11861 hc262 hc263
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11854, none, 1, none⟩] hc261 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨11854, none, 1, none⟩] 5 11861 hc262 hc263 (by decide) hok262 hok263

def hc259 : HCert := HCert.splitP 5 11853 hc260 hc261
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨5926, none, 1, none⟩] hc259 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨5926, none, 1, none⟩] 5 11853 hc260 hc261 (by decide) hok260 hok261

def hc257 : HCert := HCert.splitP 5 5925 hc258 hc259
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨2962, none, 1, none⟩] hc257 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨2962, none, 1, none⟩] 5 5925 hc258 hc259 (by decide) hok258 hok259

def hc255 : HCert := HCert.splitP 5 2961 hc256 hc257
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1480, none, 1, none⟩] hc255 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1480, none, 1, none⟩] 5 2961 hc256 hc257 (by decide) hok256 hok257

def hc253 : HCert := HCert.splitP 5 1479 hc254 hc255
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1478, none, 1, none⟩] hc253 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨1478, none, 1, none⟩] 5 1479 hc254 hc255 (by decide) hok254 hok255

def hc251 : HCert := HCert.splitP 5 1477 hc252 hc253
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨738, none, 1, none⟩] hc251 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨738, none, 1, none⟩] 5 1477 hc252 hc253 (by decide) hok252 hok253

def hc249 : HCert := HCert.splitP 5 737 hc250 hc251
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨734, none, 1, none⟩] hc249 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨734, none, 1, none⟩] 5 737 hc250 hc251 (by decide) hok250 hok251

def hc247 : HCert := HCert.splitP 5 733 hc248 hc249
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨366, none, 1, none⟩] hc247 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 8, none⟩, ⟨366, none, 1, none⟩] 5 733 hc248 hc249 (by decide) hok248 hok249

def hc245 : HCert := HCert.splitE 4 7 hc246 hc247
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 7, none⟩, ⟨366, none, 1, none⟩] hc245 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 7, none⟩, ⟨366, none, 1, none⟩] 4 7 hc246 hc247 (by decide) hok246 hok247

def hc243 : HCert := HCert.splitE 4 6 hc244 hc245
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc243 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 8, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 4 6 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitE 3 7 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc241 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 7, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 3 7 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitE 3 6 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc239 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 3 6 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitE 2 7 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc237 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 2 7 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitE 2 6 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc235 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 2 6 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitE 0 7 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc233 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 0 7 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitE 0 6 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] hc231 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 6, none⟩, ⟨366, none, 1, none⟩] 0 6 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitE 4 5 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 5, none⟩, ⟨366, none, 1, none⟩] hc229 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 5, none⟩, ⟨366, none, 1, none⟩] 4 5 hc230 hc231 (by decide) hok230 hok231

def hc193 : HCert := HCert.splitE 4 4 hc194 hc229
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc193 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 6, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 4 4 hc194 hc229 (by decide) hok194 hok229

def hc191 : HCert := HCert.splitE 3 5 hc192 hc193
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc191 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 5, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 3 5 hc192 hc193 (by decide) hok192 hok193

def hc189 : HCert := HCert.splitE 3 4 hc190 hc191
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc189 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 3 4 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitE 2 5 hc188 hc189
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc187 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 2 5 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitE 2 4 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc185 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 2 4 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitE 0 5 hc184 hc185
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc183 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 0 5 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitE 0 4 hc182 hc183
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] hc181 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 4, none⟩, ⟨366, none, 1, none⟩] 0 4 hc182 hc183 (by decide) hok182 hok183

def hc179 : HCert := HCert.splitE 4 3 hc180 hc181
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 3, none⟩, ⟨366, none, 1, none⟩] hc179 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 3, none⟩, ⟨366, none, 1, none⟩] 4 3 hc180 hc181 (by decide) hok180 hok181

def hc177 : HCert := HCert.splitE 4 2 hc178 hc179
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc177 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 4, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 4 2 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitE 3 3 hc176 hc177
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc175 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 3, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 3 3 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitE 3 2 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc173 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 3 2 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitE 2 3 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc171 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 2 3 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitE 2 2 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc169 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 2 2 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitE 0 3 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc167 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 0 3 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitE 0 2 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc165 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 0 2 hc166 hc167 (by decide) hok166 hok167

def hc164 : HCert := HCert.splitE 1 1 hc165 hc270
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] hc164 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 2, none⟩, ⟨366, none, 1, none⟩] 1 1 hc165 hc270 (by decide) hok165 hok270

def hc162 : HCert := HCert.splitE 4 1 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc162 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 2, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] 4 1 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitE 3 1 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc160 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] 3 1 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitE 2 1 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc158 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] 2 1 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitE 0 1 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] hc156 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨366, none, 1, none⟩] 0 1 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 5 365 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨359, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨359, none, 1, none⟩] 5 365 hc155 hc156 (by decide) hok155 hok156

def hc153 : HCert := HCert.tight 4 hc154
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨140, none, 1, none⟩] hc153 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc154 (by decide) hok154

def hc309 : HCert := HCert.splitP 4 420 hc310 hc311
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨420, none, 1, none⟩, ⟨140, none, 1, none⟩] hc309 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨420, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 420 hc310 hc311 (by decide) hok310 hok311

def hc307 : HCert := HCert.splitP 4 419 hc308 hc309
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨419, none, 1, none⟩, ⟨140, none, 1, none⟩] hc307 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨419, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 419 hc308 hc309 (by decide) hok308 hok309

def hc305 : HCert := HCert.splitP 4 418 hc306 hc307
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨418, none, 1, none⟩, ⟨140, none, 1, none⟩] hc305 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨418, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 418 hc306 hc307 (by decide) hok306 hok307

def hc303 : HCert := HCert.splitP 4 417 hc304 hc305
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨409, none, 1, none⟩, ⟨140, none, 1, none⟩] hc303 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨409, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 417 hc304 hc305 (by decide) hok304 hok305

def hc301 : HCert := HCert.splitP 4 408 hc302 hc303
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨408, none, 1, none⟩, ⟨140, none, 1, none⟩] hc301 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨408, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 408 hc302 hc303 (by decide) hok302 hok303

def hc299 : HCert := HCert.splitP 4 407 hc300 hc301
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨401, none, 1, none⟩, ⟨140, none, 1, none⟩] hc299 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨401, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 407 hc300 hc301 (by decide) hok300 hok301

def hc297 : HCert := HCert.splitP 4 400 hc298 hc299
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨400, none, 1, none⟩, ⟨140, none, 1, none⟩] hc297 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨400, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 400 hc298 hc299 (by decide) hok298 hok299

def hc295 : HCert := HCert.splitP 4 399 hc296 hc297
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨397, none, 1, none⟩, ⟨140, none, 1, none⟩] hc295 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨397, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 399 hc296 hc297 (by decide) hok296 hok297

def hc293 : HCert := HCert.splitP 4 396 hc294 hc295
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨396, none, 1, none⟩, ⟨140, none, 1, none⟩] hc293 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨396, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 396 hc294 hc295 (by decide) hok294 hok295

def hc291 : HCert := HCert.splitP 4 395 hc292 hc293
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨389, none, 1, none⟩, ⟨140, none, 1, none⟩] hc291 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨389, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 395 hc292 hc293 (by decide) hok292 hok293

def hc289 : HCert := HCert.splitP 4 388 hc290 hc291
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨388, none, 1, none⟩, ⟨140, none, 1, none⟩] hc289 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨388, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 388 hc290 hc291 (by decide) hok290 hok291

def hc287 : HCert := HCert.splitP 4 387 hc288 hc289
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨383, none, 1, none⟩, ⟨140, none, 1, none⟩] hc287 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨383, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 387 hc288 hc289 (by decide) hok288 hok289

def hc285 : HCert := HCert.splitP 4 382 hc286 hc287
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨382, none, 1, none⟩, ⟨140, none, 1, none⟩] hc285 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨382, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 382 hc286 hc287 (by decide) hok286 hok287

def hc283 : HCert := HCert.splitP 4 381 hc284 hc285
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨379, none, 1, none⟩, ⟨140, none, 1, none⟩] hc283 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨379, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 381 hc284 hc285 (by decide) hok284 hok285

def hc281 : HCert := HCert.splitP 4 378 hc282 hc283
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨378, none, 1, none⟩, ⟨140, none, 1, none⟩] hc281 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨378, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 378 hc282 hc283 (by decide) hok282 hok283

def hc279 : HCert := HCert.splitP 4 377 hc280 hc281
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨373, none, 1, none⟩, ⟨140, none, 1, none⟩] hc279 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨373, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 377 hc280 hc281 (by decide) hok280 hok281

def hc277 : HCert := HCert.splitP 4 372 hc278 hc279
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨372, none, 1, none⟩, ⟨140, none, 1, none⟩] hc277 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨372, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 372 hc278 hc279 (by decide) hok278 hok279

def hc275 : HCert := HCert.splitP 4 371 hc276 hc277
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨367, none, 1, none⟩, ⟨140, none, 1, none⟩] hc275 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨367, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 371 hc276 hc277 (by decide) hok276 hok277

def hc273 : HCert := HCert.splitP 4 366 hc274 hc275
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨366, none, 1, none⟩, ⟨140, none, 1, none⟩] hc273 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨366, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 366 hc274 hc275 (by decide) hok274 hok275

def hc271 : HCert := HCert.splitP 4 365 hc272 hc273
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨359, none, 1, none⟩, ⟨140, none, 1, none⟩] hc271 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨359, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 365 hc272 hc273 (by decide) hok272 hok273

def hc152 : HCert := HCert.splitP 4 358 hc153 hc271
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, none, 1, none⟩, ⟨140, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨358, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 358 hc153 hc271 (by decide) hok153 hok271

def hc150 : HCert := HCert.splitP 4 357 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨353, none, 1, none⟩, ⟨140, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨353, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 357 hc151 hc152 (by decide) hok151 hok152

def hc147 : HCert := HCert.splitP 4 352 hc148 hc150
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨352, none, 1, none⟩, ⟨140, none, 1, none⟩] hc147 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨352, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 352 hc148 hc150 (by decide) hok148 hok150

def hc145 : HCert := HCert.splitP 4 351 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨349, none, 1, none⟩, ⟨140, none, 1, none⟩] hc145 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨349, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 351 hc146 hc147 (by decide) hok146 hok147

def hc142 : HCert := HCert.splitP 4 348 hc143 hc145
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, none, 1, none⟩, ⟨140, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨348, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 348 hc143 hc145 (by decide) hok143 hok145

def hc140 : HCert := HCert.splitP 4 347 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, none, 1, none⟩, ⟨140, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨347, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 347 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 346 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, none, 1, none⟩, ⟨140, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨346, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 346 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 345 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, none, 1, none⟩, ⟨140, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨337, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 345 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 336 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, none, 1, none⟩, ⟨140, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨336, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 336 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 335 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, none, 1, none⟩, ⟨140, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨331, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 335 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 330 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, none, 1, none⟩, ⟨140, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨330, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 330 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 329 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, none, 1, none⟩, ⟨140, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨317, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 329 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 316 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, none, 1, none⟩, ⟨140, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨316, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 316 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 315 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, none, 1, none⟩, ⟨140, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨313, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 315 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 312 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, none, 1, none⟩, ⟨140, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨312, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 312 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 311 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, none, 1, none⟩, ⟨140, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨311, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 311 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 310 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, none, 1, none⟩, ⟨140, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨310, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 310 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 309 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, none, 1, none⟩, ⟨140, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨307, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 309 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 306 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, none, 1, none⟩, ⟨140, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨306, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 306 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 305 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, none, 1, none⟩, ⟨140, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨293, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 305 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 292 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, none, 1, none⟩, ⟨140, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨292, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 292 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 291 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, none, 1, none⟩, ⟨140, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨283, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 291 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 282 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, none, 1, none⟩, ⟨140, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨282, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 282 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 281 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, none, 1, none⟩, ⟨140, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨281, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 281 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 280 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, none, 1, none⟩, ⟨140, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨280, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 280 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 279 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, none, 1, none⟩, ⟨140, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨277, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 279 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 276 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, none, 1, none⟩, ⟨140, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨276, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 276 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 275 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, none, 1, none⟩, ⟨140, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨271, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 275 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 270 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, none, 1, none⟩, ⟨140, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨270, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 270 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 269 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, none, 1, none⟩, ⟨140, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨269, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 269 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 268 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, none, 1, none⟩, ⟨140, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨268, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 268 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 267 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, none, 1, none⟩, ⟨140, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨263, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 267 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 262 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, none, 1, none⟩, ⟨140, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨262, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 262 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 261 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, none, 1, none⟩, ⟨140, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨257, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 261 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 256 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, none, 1, none⟩, ⟨140, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨256, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 256 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 255 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, none, 1, none⟩, ⟨140, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨251, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 255 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 250 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, none, 1, none⟩, ⟨140, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨250, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 250 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 249 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, none, 1, none⟩, ⟨140, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨241, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 249 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 240 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, none, 1, none⟩, ⟨140, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨240, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 240 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 239 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, none, 1, none⟩, ⟨140, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨239, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 239 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 238 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, none, 1, none⟩, ⟨140, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨238, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 238 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 237 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, none, 1, none⟩, ⟨140, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨233, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 237 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 232 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, none, 1, none⟩, ⟨140, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨232, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 232 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 231 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, none, 1, none⟩, ⟨140, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨229, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 231 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 228 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, none, 1, none⟩, ⟨140, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨228, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 228 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 227 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, none, 1, none⟩, ⟨140, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨227, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 227 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 226 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, none, 1, none⟩, ⟨140, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨226, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 226 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 225 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, none, 1, none⟩, ⟨140, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨223, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 225 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 222 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, none, 1, none⟩, ⟨140, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨222, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 222 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 221 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, none, 1, none⟩, ⟨140, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨211, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 221 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 210 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, none, 1, none⟩, ⟨140, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨210, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 210 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 209 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, none, 1, none⟩, ⟨140, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨199, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 209 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 198 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, none, 1, none⟩, ⟨140, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨198, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 198 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 197 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, none, 1, none⟩, ⟨140, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨197, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 197 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 196 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, none, 1, none⟩, ⟨140, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨196, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 196 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 195 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, none, 1, none⟩, ⟨140, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨193, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 195 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 192 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, none, 1, none⟩, ⟨140, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨192, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 192 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 191 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, none, 1, none⟩, ⟨140, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨191, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 191 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 190 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, none, 1, none⟩, ⟨140, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨190, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 190 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 189 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, none, 1, none⟩, ⟨140, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨181, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 189 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 180 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, none, 1, none⟩, ⟨140, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨180, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 180 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 179 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, none, 1, none⟩, ⟨140, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨179, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 179 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 178 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, none, 1, none⟩, ⟨140, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨178, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 178 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 177 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, none, 1, none⟩, ⟨140, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨173, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 177 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 172 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, none, 1, none⟩, ⟨140, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨172, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 172 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 171 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, none, 1, none⟩, ⟨140, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨167, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 171 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 166 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, none, 1, none⟩, ⟨140, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨166, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 166 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 165 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, none, 1, none⟩, ⟨140, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨163, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 165 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 162 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, none, 1, none⟩, ⟨140, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨162, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 162 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 161 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, none, 1, none⟩, ⟨140, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨157, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 161 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 156 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, none, 1, none⟩, ⟨140, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨156, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 156 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 155 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, none, 1, none⟩, ⟨140, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨151, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 155 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 150 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, none, 1, none⟩, ⟨140, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨150, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 150 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 149 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, none, 1, none⟩, ⟨140, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨149, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 149 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 148 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩, ⟨140, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 148 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 147 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] 4 147 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R09Box

#print axioms LibAOmega6Q5R09Box.cert_ok

#print axioms LibAOmega6Q5R09Box.hok1
#print axioms LibAOmega6Q5R09Box.hok3
#print axioms LibAOmega6Q5R09Box.hok5
#print axioms LibAOmega6Q5R09Box.hok7
#print axioms LibAOmega6Q5R09Box.hok9
#print axioms LibAOmega6Q5R09Box.hok11
#print axioms LibAOmega6Q5R09Box.hok13
#print axioms LibAOmega6Q5R09Box.hok15
#print axioms LibAOmega6Q5R09Box.hok17
#print axioms LibAOmega6Q5R09Box.hok19
#print axioms LibAOmega6Q5R09Box.hok21
#print axioms LibAOmega6Q5R09Box.hok23
#print axioms LibAOmega6Q5R09Box.hok25
#print axioms LibAOmega6Q5R09Box.hok27
#print axioms LibAOmega6Q5R09Box.hok29
#print axioms LibAOmega6Q5R09Box.hok31
#print axioms LibAOmega6Q5R09Box.hok33
#print axioms LibAOmega6Q5R09Box.hok35
#print axioms LibAOmega6Q5R09Box.hok37
#print axioms LibAOmega6Q5R09Box.hok39
#print axioms LibAOmega6Q5R09Box.hok41
#print axioms LibAOmega6Q5R09Box.hok43
#print axioms LibAOmega6Q5R09Box.hok45
#print axioms LibAOmega6Q5R09Box.hok47
#print axioms LibAOmega6Q5R09Box.hok49
#print axioms LibAOmega6Q5R09Box.hok51
#print axioms LibAOmega6Q5R09Box.hok53
#print axioms LibAOmega6Q5R09Box.hok55
#print axioms LibAOmega6Q5R09Box.hok57
#print axioms LibAOmega6Q5R09Box.hok59
#print axioms LibAOmega6Q5R09Box.hok61
#print axioms LibAOmega6Q5R09Box.hok63
#print axioms LibAOmega6Q5R09Box.hok65
#print axioms LibAOmega6Q5R09Box.hok67
#print axioms LibAOmega6Q5R09Box.hok69
#print axioms LibAOmega6Q5R09Box.hok71
#print axioms LibAOmega6Q5R09Box.hok73
#print axioms LibAOmega6Q5R09Box.hok75
#print axioms LibAOmega6Q5R09Box.hok77
#print axioms LibAOmega6Q5R09Box.hok79
#print axioms LibAOmega6Q5R09Box.hok81
#print axioms LibAOmega6Q5R09Box.hok83
#print axioms LibAOmega6Q5R09Box.hok85
#print axioms LibAOmega6Q5R09Box.hok87
#print axioms LibAOmega6Q5R09Box.hok89
#print axioms LibAOmega6Q5R09Box.hok91
#print axioms LibAOmega6Q5R09Box.hok93
#print axioms LibAOmega6Q5R09Box.hok95
#print axioms LibAOmega6Q5R09Box.hok97
#print axioms LibAOmega6Q5R09Box.hok99
#print axioms LibAOmega6Q5R09Box.hok101
#print axioms LibAOmega6Q5R09Box.hok103
#print axioms LibAOmega6Q5R09Box.hok105
#print axioms LibAOmega6Q5R09Box.hok107
#print axioms LibAOmega6Q5R09Box.hok109
#print axioms LibAOmega6Q5R09Box.hok111
#print axioms LibAOmega6Q5R09Box.hok113
#print axioms LibAOmega6Q5R09Box.hok115
#print axioms LibAOmega6Q5R09Box.hok117
#print axioms LibAOmega6Q5R09Box.hok119
#print axioms LibAOmega6Q5R09Box.hok121
#print axioms LibAOmega6Q5R09Box.hok123
#print axioms LibAOmega6Q5R09Box.hok125
#print axioms LibAOmega6Q5R09Box.hok127
#print axioms LibAOmega6Q5R09Box.hok129
#print axioms LibAOmega6Q5R09Box.hok131
#print axioms LibAOmega6Q5R09Box.hok133
#print axioms LibAOmega6Q5R09Box.hok135
#print axioms LibAOmega6Q5R09Box.hok137
#print axioms LibAOmega6Q5R09Box.hok139
#print axioms LibAOmega6Q5R09Box.hok141
#print axioms LibAOmega6Q5R09Box.hok146
#print axioms LibAOmega6Q5R09Box.hok151
#print axioms LibAOmega6Q5R09Box.hok155
#print axioms LibAOmega6Q5R09Box.hok157
#print axioms LibAOmega6Q5R09Box.hok159
#print axioms LibAOmega6Q5R09Box.hok161
#print axioms LibAOmega6Q5R09Box.hok163
#print axioms LibAOmega6Q5R09Box.hok166
#print axioms LibAOmega6Q5R09Box.hok168
#print axioms LibAOmega6Q5R09Box.hok170
#print axioms LibAOmega6Q5R09Box.hok172
#print axioms LibAOmega6Q5R09Box.hok174
#print axioms LibAOmega6Q5R09Box.hok176
#print axioms LibAOmega6Q5R09Box.hok178
#print axioms LibAOmega6Q5R09Box.hok180
#print axioms LibAOmega6Q5R09Box.hok182
#print axioms LibAOmega6Q5R09Box.hok184
#print axioms LibAOmega6Q5R09Box.hok186
#print axioms LibAOmega6Q5R09Box.hok188
#print axioms LibAOmega6Q5R09Box.hok190
#print axioms LibAOmega6Q5R09Box.hok192
#print axioms LibAOmega6Q5R09Box.hok195
#print axioms LibAOmega6Q5R09Box.hok197
#print axioms LibAOmega6Q5R09Box.hok199
#print axioms LibAOmega6Q5R09Box.hok201
#print axioms LibAOmega6Q5R09Box.hok203
#print axioms LibAOmega6Q5R09Box.hok205
#print axioms LibAOmega6Q5R09Box.hok207
#print axioms LibAOmega6Q5R09Box.hok209
#print axioms LibAOmega6Q5R09Box.hok211
#print axioms LibAOmega6Q5R09Box.hok213
#print axioms LibAOmega6Q5R09Box.hok215
#print axioms LibAOmega6Q5R09Box.hok217
#print axioms LibAOmega6Q5R09Box.hok219
#print axioms LibAOmega6Q5R09Box.hok221
#print axioms LibAOmega6Q5R09Box.hok225
#print axioms LibAOmega6Q5R09Box.hok226
#print axioms LibAOmega6Q5R09Box.hok227
#print axioms LibAOmega6Q5R09Box.hok228
#print axioms LibAOmega6Q5R09Box.hok230
#print axioms LibAOmega6Q5R09Box.hok232
#print axioms LibAOmega6Q5R09Box.hok234
#print axioms LibAOmega6Q5R09Box.hok236
#print axioms LibAOmega6Q5R09Box.hok238
#print axioms LibAOmega6Q5R09Box.hok240
#print axioms LibAOmega6Q5R09Box.hok242
#print axioms LibAOmega6Q5R09Box.hok244
#print axioms LibAOmega6Q5R09Box.hok246
#print axioms LibAOmega6Q5R09Box.hok248
#print axioms LibAOmega6Q5R09Box.hok250
#print axioms LibAOmega6Q5R09Box.hok252
#print axioms LibAOmega6Q5R09Box.hok254
#print axioms LibAOmega6Q5R09Box.hok256
#print axioms LibAOmega6Q5R09Box.hok258
#print axioms LibAOmega6Q5R09Box.hok260
#print axioms LibAOmega6Q5R09Box.hok262
#print axioms LibAOmega6Q5R09Box.hok266
#print axioms LibAOmega6Q5R09Box.hok267
#print axioms LibAOmega6Q5R09Box.hok268
#print axioms LibAOmega6Q5R09Box.hok269
#print axioms LibAOmega6Q5R09Box.hok270
#print axioms LibAOmega6Q5R09Box.hok272
#print axioms LibAOmega6Q5R09Box.hok274
#print axioms LibAOmega6Q5R09Box.hok276
#print axioms LibAOmega6Q5R09Box.hok278
#print axioms LibAOmega6Q5R09Box.hok280
#print axioms LibAOmega6Q5R09Box.hok282
#print axioms LibAOmega6Q5R09Box.hok284
#print axioms LibAOmega6Q5R09Box.hok286
#print axioms LibAOmega6Q5R09Box.hok288
#print axioms LibAOmega6Q5R09Box.hok290
#print axioms LibAOmega6Q5R09Box.hok292
#print axioms LibAOmega6Q5R09Box.hok294
#print axioms LibAOmega6Q5R09Box.hok296
#print axioms LibAOmega6Q5R09Box.hok298
#print axioms LibAOmega6Q5R09Box.hok300
#print axioms LibAOmega6Q5R09Box.hok302
#print axioms LibAOmega6Q5R09Box.hok304
#print axioms LibAOmega6Q5R09Box.hok306
#print axioms LibAOmega6Q5R09Box.hok308
#print axioms LibAOmega6Q5R09Box.hok310
#print axioms LibAOmega6Q5R09Box.hok311
#print axioms LibAOmega6Q5R09Box.hok144
#print axioms LibAOmega6Q5R09Box.hok149
#print axioms LibAOmega6Q5R09Box.hok143
#print axioms LibAOmega6Q5R09Box.hok148
#print axioms LibAOmega6Q5R09Box.hok224
#print axioms LibAOmega6Q5R09Box.hok223
#print axioms LibAOmega6Q5R09Box.hok222
#print axioms LibAOmega6Q5R09Box.hok220
#print axioms LibAOmega6Q5R09Box.hok218
#print axioms LibAOmega6Q5R09Box.hok216
#print axioms LibAOmega6Q5R09Box.hok214
#print axioms LibAOmega6Q5R09Box.hok212
#print axioms LibAOmega6Q5R09Box.hok210
#print axioms LibAOmega6Q5R09Box.hok208
#print axioms LibAOmega6Q5R09Box.hok206
#print axioms LibAOmega6Q5R09Box.hok204
#print axioms LibAOmega6Q5R09Box.hok202
#print axioms LibAOmega6Q5R09Box.hok200
#print axioms LibAOmega6Q5R09Box.hok198
#print axioms LibAOmega6Q5R09Box.hok196
#print axioms LibAOmega6Q5R09Box.hok194
#print axioms LibAOmega6Q5R09Box.hok265
#print axioms LibAOmega6Q5R09Box.hok264
#print axioms LibAOmega6Q5R09Box.hok263
#print axioms LibAOmega6Q5R09Box.hok261
#print axioms LibAOmega6Q5R09Box.hok259
#print axioms LibAOmega6Q5R09Box.hok257
#print axioms LibAOmega6Q5R09Box.hok255
#print axioms LibAOmega6Q5R09Box.hok253
#print axioms LibAOmega6Q5R09Box.hok251
#print axioms LibAOmega6Q5R09Box.hok249
#print axioms LibAOmega6Q5R09Box.hok247
#print axioms LibAOmega6Q5R09Box.hok245
#print axioms LibAOmega6Q5R09Box.hok243
#print axioms LibAOmega6Q5R09Box.hok241
#print axioms LibAOmega6Q5R09Box.hok239
#print axioms LibAOmega6Q5R09Box.hok237
#print axioms LibAOmega6Q5R09Box.hok235
#print axioms LibAOmega6Q5R09Box.hok233
#print axioms LibAOmega6Q5R09Box.hok231
#print axioms LibAOmega6Q5R09Box.hok229
#print axioms LibAOmega6Q5R09Box.hok193
#print axioms LibAOmega6Q5R09Box.hok191
#print axioms LibAOmega6Q5R09Box.hok189
#print axioms LibAOmega6Q5R09Box.hok187
#print axioms LibAOmega6Q5R09Box.hok185
#print axioms LibAOmega6Q5R09Box.hok183
#print axioms LibAOmega6Q5R09Box.hok181
#print axioms LibAOmega6Q5R09Box.hok179
#print axioms LibAOmega6Q5R09Box.hok177
#print axioms LibAOmega6Q5R09Box.hok175
#print axioms LibAOmega6Q5R09Box.hok173
#print axioms LibAOmega6Q5R09Box.hok171
#print axioms LibAOmega6Q5R09Box.hok169
#print axioms LibAOmega6Q5R09Box.hok167
#print axioms LibAOmega6Q5R09Box.hok165
#print axioms LibAOmega6Q5R09Box.hok164
#print axioms LibAOmega6Q5R09Box.hok162
#print axioms LibAOmega6Q5R09Box.hok160
#print axioms LibAOmega6Q5R09Box.hok158
#print axioms LibAOmega6Q5R09Box.hok156
#print axioms LibAOmega6Q5R09Box.hok154
#print axioms LibAOmega6Q5R09Box.hok153
#print axioms LibAOmega6Q5R09Box.hok309
#print axioms LibAOmega6Q5R09Box.hok307
#print axioms LibAOmega6Q5R09Box.hok305
#print axioms LibAOmega6Q5R09Box.hok303
#print axioms LibAOmega6Q5R09Box.hok301
#print axioms LibAOmega6Q5R09Box.hok299
#print axioms LibAOmega6Q5R09Box.hok297
#print axioms LibAOmega6Q5R09Box.hok295
#print axioms LibAOmega6Q5R09Box.hok293
#print axioms LibAOmega6Q5R09Box.hok291
#print axioms LibAOmega6Q5R09Box.hok289
#print axioms LibAOmega6Q5R09Box.hok287
#print axioms LibAOmega6Q5R09Box.hok285
#print axioms LibAOmega6Q5R09Box.hok283
#print axioms LibAOmega6Q5R09Box.hok281
#print axioms LibAOmega6Q5R09Box.hok279
#print axioms LibAOmega6Q5R09Box.hok277
#print axioms LibAOmega6Q5R09Box.hok275
#print axioms LibAOmega6Q5R09Box.hok273
#print axioms LibAOmega6Q5R09Box.hok271
#print axioms LibAOmega6Q5R09Box.hok152
#print axioms LibAOmega6Q5R09Box.hok150
#print axioms LibAOmega6Q5R09Box.hok147
#print axioms LibAOmega6Q5R09Box.hok145
#print axioms LibAOmega6Q5R09Box.hok142
#print axioms LibAOmega6Q5R09Box.hok140
#print axioms LibAOmega6Q5R09Box.hok138
#print axioms LibAOmega6Q5R09Box.hok136
#print axioms LibAOmega6Q5R09Box.hok134
#print axioms LibAOmega6Q5R09Box.hok132
#print axioms LibAOmega6Q5R09Box.hok130
#print axioms LibAOmega6Q5R09Box.hok128
#print axioms LibAOmega6Q5R09Box.hok126
#print axioms LibAOmega6Q5R09Box.hok124
#print axioms LibAOmega6Q5R09Box.hok122
#print axioms LibAOmega6Q5R09Box.hok120
#print axioms LibAOmega6Q5R09Box.hok118
#print axioms LibAOmega6Q5R09Box.hok116
#print axioms LibAOmega6Q5R09Box.hok114
#print axioms LibAOmega6Q5R09Box.hok112
#print axioms LibAOmega6Q5R09Box.hok110
#print axioms LibAOmega6Q5R09Box.hok108
#print axioms LibAOmega6Q5R09Box.hok106
#print axioms LibAOmega6Q5R09Box.hok104
#print axioms LibAOmega6Q5R09Box.hok102
#print axioms LibAOmega6Q5R09Box.hok100
#print axioms LibAOmega6Q5R09Box.hok98
#print axioms LibAOmega6Q5R09Box.hok96
#print axioms LibAOmega6Q5R09Box.hok94
#print axioms LibAOmega6Q5R09Box.hok92
#print axioms LibAOmega6Q5R09Box.hok90
#print axioms LibAOmega6Q5R09Box.hok88
#print axioms LibAOmega6Q5R09Box.hok86
#print axioms LibAOmega6Q5R09Box.hok84
#print axioms LibAOmega6Q5R09Box.hok82
#print axioms LibAOmega6Q5R09Box.hok80
#print axioms LibAOmega6Q5R09Box.hok78
#print axioms LibAOmega6Q5R09Box.hok76
#print axioms LibAOmega6Q5R09Box.hok74
#print axioms LibAOmega6Q5R09Box.hok72
#print axioms LibAOmega6Q5R09Box.hok70
#print axioms LibAOmega6Q5R09Box.hok68
#print axioms LibAOmega6Q5R09Box.hok66
#print axioms LibAOmega6Q5R09Box.hok64
#print axioms LibAOmega6Q5R09Box.hok62
#print axioms LibAOmega6Q5R09Box.hok60
#print axioms LibAOmega6Q5R09Box.hok58
#print axioms LibAOmega6Q5R09Box.hok56
#print axioms LibAOmega6Q5R09Box.hok54
#print axioms LibAOmega6Q5R09Box.hok52
#print axioms LibAOmega6Q5R09Box.hok50
#print axioms LibAOmega6Q5R09Box.hok48
#print axioms LibAOmega6Q5R09Box.hok46
#print axioms LibAOmega6Q5R09Box.hok44
#print axioms LibAOmega6Q5R09Box.hok42
#print axioms LibAOmega6Q5R09Box.hok40
#print axioms LibAOmega6Q5R09Box.hok38
#print axioms LibAOmega6Q5R09Box.hok36
#print axioms LibAOmega6Q5R09Box.hok34
#print axioms LibAOmega6Q5R09Box.hok32
#print axioms LibAOmega6Q5R09Box.hok30
#print axioms LibAOmega6Q5R09Box.hok28
#print axioms LibAOmega6Q5R09Box.hok26
#print axioms LibAOmega6Q5R09Box.hok24
#print axioms LibAOmega6Q5R09Box.hok22
#print axioms LibAOmega6Q5R09Box.hok20
#print axioms LibAOmega6Q5R09Box.hok18
#print axioms LibAOmega6Q5R09Box.hok16
#print axioms LibAOmega6Q5R09Box.hok14
#print axioms LibAOmega6Q5R09Box.hok12
#print axioms LibAOmega6Q5R09Box.hok10
#print axioms LibAOmega6Q5R09Box.hok8
#print axioms LibAOmega6Q5R09Box.hok6
#print axioms LibAOmega6Q5R09Box.hok4
#print axioms LibAOmega6Q5R09Box.hok2
#print axioms LibAOmega6Q5R09Box.hok0
