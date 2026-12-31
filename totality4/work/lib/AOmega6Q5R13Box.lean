/-
  lib/AOmega6Q5R13Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R13 above the chunks (89 inner nodes, 1 holes, 86 chunks in 8 modules, 140469 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R13C00
import lib.AOmega6Q5R13C01
import lib.AOmega6Q5R13C02
import lib.AOmega6Q5R13C03
import lib.AOmega6Q5R13C04
import lib.AOmega6Q5R13C05
import lib.AOmega6Q5R13C06
import lib.AOmega6Q5R13C07

set_option maxRecDepth 100000

namespace LibAOmega6Q5R13Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R13C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨164, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R13C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R13C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨164, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R13C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R13C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨164, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R13C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R13C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨164, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R13C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R13C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨164, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R13C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R13C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨164, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R13C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R13C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨164, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R13C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R13C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨164, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R13C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R13C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨164, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R13C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R13C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨164, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R13C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R13C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨164, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R13C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R13C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨164, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R13C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R13C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨164, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R13C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R13C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨164, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R13C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R13C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨164, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R13C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R13C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨164, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R13C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R13C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨164, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R13C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R13C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨164, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R13C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R13C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨164, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R13C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R13C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨164, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R13C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R13C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨164, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R13C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R13C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨164, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R13C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R13C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨164, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R13C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R13C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨164, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R13C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R13C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨164, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R13C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R13C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨164, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R13C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R13C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨164, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R13C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R13C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨164, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R13C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R13C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨164, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R13C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R13C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨164, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R13C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R13C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨164, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R13C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R13C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨164, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R13C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R13C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨164, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R13C00.ok65

def hc70 : HCert := HCert.base LibAOmega6Q5R13C00.c70
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨164, none, 1, none⟩] hc70 = true := base_okH LibAOmega6Q5R13C00.ok70

def hc74 : HCert := HCert.base LibAOmega6Q5R13C00.c74
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨263, (some 267), 1, none⟩] hc74 = true := base_okH LibAOmega6Q5R13C00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q5R13C00.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R13C00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R13C00.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R13C00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R13C00.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, (some 1)⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R13C00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R13C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 1, (some 1)⟩, ⟨268, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R13C00.ok82

def hc85 : HCert := HCert.base LibAOmega6Q5R13C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R13C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R13C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R13C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R13C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R13C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R13C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R13C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R13C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 2, (some 2)⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R13C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R13C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 3, (some 3)⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R13C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R13C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 2, (some 2)⟩, ⟨268, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R13C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R13C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 3, (some 3)⟩, ⟨268, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R13C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R13C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R13C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R13C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R13C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R13C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R13C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R13C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R13C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R13C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 4, (some 4)⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R13C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R13C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 5, (some 5)⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R13C00.ok111

def hc114 : HCert := HCert.base LibAOmega6Q5R13C00.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R13C00.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R13C00.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R13C00.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R13C00.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R13C00.ok118

def hc120 : HCert := HCert.base LibAOmega6Q5R13C00.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R13C00.ok120

def hc122 : HCert := HCert.base LibAOmega6Q5R13C00.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R13C00.ok122

def hc123 : HCert := HCert.base LibAOmega6Q5R13C01.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 7, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R13C01.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R13C01.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 5, (some 5)⟩, ⟨268, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R13C01.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R13C01.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R13C01.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R13C01.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R13C01.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R13C01.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R13C01.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R13C01.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R13C01.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R13C02.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, (some 6)⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R13C02.ok135

def hc136 : HCert := HCert.base LibAOmega6Q5R13C03.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 7, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R13C03.ok136

def hc137 : HCert := HCert.base LibAOmega6Q5R13C03.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R13C03.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R13C03.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨164, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R13C03.ok139

def hc143 : HCert := HCert.base LibAOmega6Q5R13C03.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, (some 269), 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R13C03.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R13C03.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R13C03.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R13C03.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R13C03.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R13C03.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, (some 1)⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R13C03.ok149

def hc152 : HCert := HCert.base LibAOmega6Q5R13C03.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R13C03.ok152

def hc153 : HCert := HCert.base LibAOmega6Q5R13C04.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R13C04.ok153

def hc154 : HCert := HCert.base LibAOmega6Q5R13C04.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R13C04.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R13C04.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨164, none, 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R13C04.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R13C05.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨164, none, 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R13C05.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R13C05.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨164, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R13C05.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R13C05.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨164, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R13C05.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R13C05.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨164, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R13C05.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R13C06.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨164, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R13C06.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R13C06.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨164, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R13C06.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R13C06.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨164, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R13C06.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R13C06.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨164, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R13C06.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R13C06.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨164, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R13C06.ok174

def hc175 : HCert := HCert.base LibAOmega6Q5R13C07.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨293, none, 1, none⟩, ⟨164, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R13C07.ok175

def hc68 : HCert := HCert.hole
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨257, none, 1, none⟩] hc68 = true := hole_okH (by decide)

def hc67 : HCert := HCert.tight 4 hc68
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨164, none, 1, none⟩] hc67 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨164, none, 1, none⟩] 4 hc68 (by decide) hok68

def hc121 : HCert := HCert.splitE 3 6 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc121 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 3 6 hc122 hc123 (by decide) hok122 hok123

def hc119 : HCert := HCert.splitE 2 7 hc120 hc121
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc119 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 2 7 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitE 2 6 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc117 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 2 6 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitE 0 7 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc115 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 0 7 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitE 0 6 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] hc113 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 0 6 hc114 hc115 (by decide) hok114 hok115

def hc134 : HCert := HCert.splitE 3 6 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc134 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 3 6 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitE 2 7 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc132 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 2 7 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitE 2 6 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc130 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 2 6 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitE 0 7 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc128 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 0 7 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitE 0 6 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] hc126 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 0 6 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitE 4 5 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] hc124 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] 4 5 hc125 hc126 (by decide) hok125 hok126

def hc112 : HCert := HCert.splitE 4 4 hc113 hc124
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc112 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 4 4 hc113 hc124 (by decide) hok113 hok124

def hc110 : HCert := HCert.splitE 3 5 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 5, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc110 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 5, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 3 5 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitE 3 4 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc108 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 3 4 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitE 2 5 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc106 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 2 5 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitE 2 4 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc104 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 2 4 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitE 0 5 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc102 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 0 5 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitE 0 4 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] hc100 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 0 4 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitE 4 3 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] hc98 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] 4 3 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitE 4 2 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc96 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 4 2 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitE 3 3 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 3, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc94 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 3, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 3 3 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitE 3 2 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc92 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 3 2 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitE 2 3 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc90 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 2 3 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitE 2 2 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc88 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 2 2 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitE 0 3 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc86 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 0 3 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitE 0 2 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc84 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 0 2 hc85 hc86 (by decide) hok85 hok86

def hc83 : HCert := HCert.splitE 1 1 hc84 hc137
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] hc83 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 1 1 hc84 hc137 (by decide) hok84 hok137

def hc81 : HCert := HCert.splitE 4 1 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc81 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 4 1 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitE 3 1 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc79 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 3 1 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitE 2 1 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc77 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 2 1 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitE 0 1 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] hc75 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 0 1 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitP 5 267 hc74 hc75
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] hc73 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] 5 267 hc74 hc75 (by decide) hok74 hok75

def hc72 : HCert := HCert.tight 4 hc73
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨164, none, 1, none⟩] hc72 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨164, none, 1, none⟩] 4 hc73 (by decide) hok73

def hc151 : HCert := HCert.splitE 4 1 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc151 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 4 1 hc152 hc153 (by decide) hok152 hok153

def hc150 : HCert := HCert.splitE 1 1 hc151 hc154
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc150 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 1 1 hc151 hc154 (by decide) hok151 hok154

def hc148 : HCert := HCert.splitE 3 1 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc148 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 3 1 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitE 2 1 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc146 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 2 1 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitE 0 1 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc144 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 0 1 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 5 269 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, none, 1, none⟩] 5 269 hc143 hc144 (by decide) hok143 hok144

def hc141 : HCert := HCert.tight 4 hc142
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨164, none, 1, none⟩] hc141 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨164, none, 1, none⟩] 4 hc142 (by decide) hok142

def hc173 : HCert := HCert.splitP 4 292 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨292, none, 1, none⟩, ⟨164, none, 1, none⟩] hc173 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨292, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 292 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitP 4 291 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨283, none, 1, none⟩, ⟨164, none, 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨283, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 291 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitP 4 282 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨282, none, 1, none⟩, ⟨164, none, 1, none⟩] hc169 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨282, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 282 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitP 4 281 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨281, none, 1, none⟩, ⟨164, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨281, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 281 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 4 280 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨280, none, 1, none⟩, ⟨164, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨280, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 280 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 4 279 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨277, none, 1, none⟩, ⟨164, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨277, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 279 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 4 276 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨276, none, 1, none⟩, ⟨164, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨276, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 276 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitP 4 275 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨271, none, 1, none⟩, ⟨164, none, 1, none⟩] hc159 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨271, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 275 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 4 270 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨270, none, 1, none⟩, ⟨164, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨270, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 270 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 4 269 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨269, none, 1, none⟩, ⟨164, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨269, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 269 hc156 hc157 (by decide) hok156 hok157

def hc140 : HCert := HCert.splitP 4 268 hc141 hc155
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, none, 1, none⟩, ⟨164, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨268, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 268 hc141 hc155 (by decide) hok141 hok155

def hc138 : HCert := HCert.splitP 4 267 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨263, none, 1, none⟩, ⟨164, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨263, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 267 hc139 hc140 (by decide) hok139 hok140

def hc71 : HCert := HCert.splitP 4 262 hc72 hc138
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, none, 1, none⟩, ⟨164, none, 1, none⟩] hc71 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨262, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 262 hc72 hc138 (by decide) hok72 hok138

def hc69 : HCert := HCert.splitP 4 261 hc70 hc71
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨257, none, 1, none⟩, ⟨164, none, 1, none⟩] hc69 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨257, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 261 hc70 hc71 (by decide) hok70 hok71

def hc66 : HCert := HCert.splitP 4 256 hc67 hc69
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨256, none, 1, none⟩, ⟨164, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨256, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 256 hc67 hc69 (by decide) hok67 hok69

def hc64 : HCert := HCert.splitP 4 255 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨251, none, 1, none⟩, ⟨164, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨251, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 255 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 250 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨250, none, 1, none⟩, ⟨164, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨250, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 250 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 249 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨241, none, 1, none⟩, ⟨164, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨241, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 249 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 240 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨240, none, 1, none⟩, ⟨164, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨240, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 240 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 239 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨239, none, 1, none⟩, ⟨164, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨239, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 239 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 238 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨238, none, 1, none⟩, ⟨164, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨238, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 238 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 237 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨233, none, 1, none⟩, ⟨164, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨233, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 237 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 232 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨232, none, 1, none⟩, ⟨164, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨232, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 232 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 231 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨229, none, 1, none⟩, ⟨164, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨229, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 231 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 228 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨228, none, 1, none⟩, ⟨164, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨228, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 228 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 227 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨227, none, 1, none⟩, ⟨164, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨227, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 227 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 226 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨226, none, 1, none⟩, ⟨164, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨226, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 226 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 225 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨223, none, 1, none⟩, ⟨164, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨223, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 225 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 222 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨222, none, 1, none⟩, ⟨164, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨222, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 222 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 221 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨211, none, 1, none⟩, ⟨164, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨211, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 221 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 210 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨210, none, 1, none⟩, ⟨164, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨210, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 210 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 209 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨199, none, 1, none⟩, ⟨164, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨199, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 209 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 198 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨198, none, 1, none⟩, ⟨164, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨198, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 198 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 197 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨197, none, 1, none⟩, ⟨164, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨197, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 197 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 196 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨196, none, 1, none⟩, ⟨164, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨196, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 196 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 195 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨193, none, 1, none⟩, ⟨164, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨193, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 195 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 192 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨192, none, 1, none⟩, ⟨164, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨192, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 192 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 191 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨191, none, 1, none⟩, ⟨164, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨191, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 191 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 190 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨190, none, 1, none⟩, ⟨164, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨190, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 190 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 189 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨181, none, 1, none⟩, ⟨164, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨181, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 189 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 180 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨180, none, 1, none⟩, ⟨164, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨180, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 180 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 179 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨179, none, 1, none⟩, ⟨164, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨179, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 179 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 178 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨178, none, 1, none⟩, ⟨164, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨178, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 178 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 177 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨173, none, 1, none⟩, ⟨164, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨173, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 177 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 172 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨172, none, 1, none⟩, ⟨164, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨172, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 172 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 171 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨167, none, 1, none⟩, ⟨164, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨167, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 171 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 166 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩, ⟨164, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 166 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 165 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] 4 165 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R13Box

#print axioms LibAOmega6Q5R13Box.cert_ok

#print axioms LibAOmega6Q5R13Box.hok1
#print axioms LibAOmega6Q5R13Box.hok3
#print axioms LibAOmega6Q5R13Box.hok5
#print axioms LibAOmega6Q5R13Box.hok7
#print axioms LibAOmega6Q5R13Box.hok9
#print axioms LibAOmega6Q5R13Box.hok11
#print axioms LibAOmega6Q5R13Box.hok13
#print axioms LibAOmega6Q5R13Box.hok15
#print axioms LibAOmega6Q5R13Box.hok17
#print axioms LibAOmega6Q5R13Box.hok19
#print axioms LibAOmega6Q5R13Box.hok21
#print axioms LibAOmega6Q5R13Box.hok23
#print axioms LibAOmega6Q5R13Box.hok25
#print axioms LibAOmega6Q5R13Box.hok27
#print axioms LibAOmega6Q5R13Box.hok29
#print axioms LibAOmega6Q5R13Box.hok31
#print axioms LibAOmega6Q5R13Box.hok33
#print axioms LibAOmega6Q5R13Box.hok35
#print axioms LibAOmega6Q5R13Box.hok37
#print axioms LibAOmega6Q5R13Box.hok39
#print axioms LibAOmega6Q5R13Box.hok41
#print axioms LibAOmega6Q5R13Box.hok43
#print axioms LibAOmega6Q5R13Box.hok45
#print axioms LibAOmega6Q5R13Box.hok47
#print axioms LibAOmega6Q5R13Box.hok49
#print axioms LibAOmega6Q5R13Box.hok51
#print axioms LibAOmega6Q5R13Box.hok53
#print axioms LibAOmega6Q5R13Box.hok55
#print axioms LibAOmega6Q5R13Box.hok57
#print axioms LibAOmega6Q5R13Box.hok59
#print axioms LibAOmega6Q5R13Box.hok61
#print axioms LibAOmega6Q5R13Box.hok63
#print axioms LibAOmega6Q5R13Box.hok65
#print axioms LibAOmega6Q5R13Box.hok70
#print axioms LibAOmega6Q5R13Box.hok74
#print axioms LibAOmega6Q5R13Box.hok76
#print axioms LibAOmega6Q5R13Box.hok78
#print axioms LibAOmega6Q5R13Box.hok80
#print axioms LibAOmega6Q5R13Box.hok82
#print axioms LibAOmega6Q5R13Box.hok85
#print axioms LibAOmega6Q5R13Box.hok87
#print axioms LibAOmega6Q5R13Box.hok89
#print axioms LibAOmega6Q5R13Box.hok91
#print axioms LibAOmega6Q5R13Box.hok93
#print axioms LibAOmega6Q5R13Box.hok95
#print axioms LibAOmega6Q5R13Box.hok97
#print axioms LibAOmega6Q5R13Box.hok99
#print axioms LibAOmega6Q5R13Box.hok101
#print axioms LibAOmega6Q5R13Box.hok103
#print axioms LibAOmega6Q5R13Box.hok105
#print axioms LibAOmega6Q5R13Box.hok107
#print axioms LibAOmega6Q5R13Box.hok109
#print axioms LibAOmega6Q5R13Box.hok111
#print axioms LibAOmega6Q5R13Box.hok114
#print axioms LibAOmega6Q5R13Box.hok116
#print axioms LibAOmega6Q5R13Box.hok118
#print axioms LibAOmega6Q5R13Box.hok120
#print axioms LibAOmega6Q5R13Box.hok122
#print axioms LibAOmega6Q5R13Box.hok123
#print axioms LibAOmega6Q5R13Box.hok125
#print axioms LibAOmega6Q5R13Box.hok127
#print axioms LibAOmega6Q5R13Box.hok129
#print axioms LibAOmega6Q5R13Box.hok131
#print axioms LibAOmega6Q5R13Box.hok133
#print axioms LibAOmega6Q5R13Box.hok135
#print axioms LibAOmega6Q5R13Box.hok136
#print axioms LibAOmega6Q5R13Box.hok137
#print axioms LibAOmega6Q5R13Box.hok139
#print axioms LibAOmega6Q5R13Box.hok143
#print axioms LibAOmega6Q5R13Box.hok145
#print axioms LibAOmega6Q5R13Box.hok147
#print axioms LibAOmega6Q5R13Box.hok149
#print axioms LibAOmega6Q5R13Box.hok152
#print axioms LibAOmega6Q5R13Box.hok153
#print axioms LibAOmega6Q5R13Box.hok154
#print axioms LibAOmega6Q5R13Box.hok156
#print axioms LibAOmega6Q5R13Box.hok158
#print axioms LibAOmega6Q5R13Box.hok160
#print axioms LibAOmega6Q5R13Box.hok162
#print axioms LibAOmega6Q5R13Box.hok164
#print axioms LibAOmega6Q5R13Box.hok166
#print axioms LibAOmega6Q5R13Box.hok168
#print axioms LibAOmega6Q5R13Box.hok170
#print axioms LibAOmega6Q5R13Box.hok172
#print axioms LibAOmega6Q5R13Box.hok174
#print axioms LibAOmega6Q5R13Box.hok175
#print axioms LibAOmega6Q5R13Box.hok68
#print axioms LibAOmega6Q5R13Box.hok67
#print axioms LibAOmega6Q5R13Box.hok121
#print axioms LibAOmega6Q5R13Box.hok119
#print axioms LibAOmega6Q5R13Box.hok117
#print axioms LibAOmega6Q5R13Box.hok115
#print axioms LibAOmega6Q5R13Box.hok113
#print axioms LibAOmega6Q5R13Box.hok134
#print axioms LibAOmega6Q5R13Box.hok132
#print axioms LibAOmega6Q5R13Box.hok130
#print axioms LibAOmega6Q5R13Box.hok128
#print axioms LibAOmega6Q5R13Box.hok126
#print axioms LibAOmega6Q5R13Box.hok124
#print axioms LibAOmega6Q5R13Box.hok112
#print axioms LibAOmega6Q5R13Box.hok110
#print axioms LibAOmega6Q5R13Box.hok108
#print axioms LibAOmega6Q5R13Box.hok106
#print axioms LibAOmega6Q5R13Box.hok104
#print axioms LibAOmega6Q5R13Box.hok102
#print axioms LibAOmega6Q5R13Box.hok100
#print axioms LibAOmega6Q5R13Box.hok98
#print axioms LibAOmega6Q5R13Box.hok96
#print axioms LibAOmega6Q5R13Box.hok94
#print axioms LibAOmega6Q5R13Box.hok92
#print axioms LibAOmega6Q5R13Box.hok90
#print axioms LibAOmega6Q5R13Box.hok88
#print axioms LibAOmega6Q5R13Box.hok86
#print axioms LibAOmega6Q5R13Box.hok84
#print axioms LibAOmega6Q5R13Box.hok83
#print axioms LibAOmega6Q5R13Box.hok81
#print axioms LibAOmega6Q5R13Box.hok79
#print axioms LibAOmega6Q5R13Box.hok77
#print axioms LibAOmega6Q5R13Box.hok75
#print axioms LibAOmega6Q5R13Box.hok73
#print axioms LibAOmega6Q5R13Box.hok72
#print axioms LibAOmega6Q5R13Box.hok151
#print axioms LibAOmega6Q5R13Box.hok150
#print axioms LibAOmega6Q5R13Box.hok148
#print axioms LibAOmega6Q5R13Box.hok146
#print axioms LibAOmega6Q5R13Box.hok144
#print axioms LibAOmega6Q5R13Box.hok142
#print axioms LibAOmega6Q5R13Box.hok141
#print axioms LibAOmega6Q5R13Box.hok173
#print axioms LibAOmega6Q5R13Box.hok171
#print axioms LibAOmega6Q5R13Box.hok169
#print axioms LibAOmega6Q5R13Box.hok167
#print axioms LibAOmega6Q5R13Box.hok165
#print axioms LibAOmega6Q5R13Box.hok163
#print axioms LibAOmega6Q5R13Box.hok161
#print axioms LibAOmega6Q5R13Box.hok159
#print axioms LibAOmega6Q5R13Box.hok157
#print axioms LibAOmega6Q5R13Box.hok155
#print axioms LibAOmega6Q5R13Box.hok140
#print axioms LibAOmega6Q5R13Box.hok138
#print axioms LibAOmega6Q5R13Box.hok71
#print axioms LibAOmega6Q5R13Box.hok69
#print axioms LibAOmega6Q5R13Box.hok66
#print axioms LibAOmega6Q5R13Box.hok64
#print axioms LibAOmega6Q5R13Box.hok62
#print axioms LibAOmega6Q5R13Box.hok60
#print axioms LibAOmega6Q5R13Box.hok58
#print axioms LibAOmega6Q5R13Box.hok56
#print axioms LibAOmega6Q5R13Box.hok54
#print axioms LibAOmega6Q5R13Box.hok52
#print axioms LibAOmega6Q5R13Box.hok50
#print axioms LibAOmega6Q5R13Box.hok48
#print axioms LibAOmega6Q5R13Box.hok46
#print axioms LibAOmega6Q5R13Box.hok44
#print axioms LibAOmega6Q5R13Box.hok42
#print axioms LibAOmega6Q5R13Box.hok40
#print axioms LibAOmega6Q5R13Box.hok38
#print axioms LibAOmega6Q5R13Box.hok36
#print axioms LibAOmega6Q5R13Box.hok34
#print axioms LibAOmega6Q5R13Box.hok32
#print axioms LibAOmega6Q5R13Box.hok30
#print axioms LibAOmega6Q5R13Box.hok28
#print axioms LibAOmega6Q5R13Box.hok26
#print axioms LibAOmega6Q5R13Box.hok24
#print axioms LibAOmega6Q5R13Box.hok22
#print axioms LibAOmega6Q5R13Box.hok20
#print axioms LibAOmega6Q5R13Box.hok18
#print axioms LibAOmega6Q5R13Box.hok16
#print axioms LibAOmega6Q5R13Box.hok14
#print axioms LibAOmega6Q5R13Box.hok12
#print axioms LibAOmega6Q5R13Box.hok10
#print axioms LibAOmega6Q5R13Box.hok8
#print axioms LibAOmega6Q5R13Box.hok6
#print axioms LibAOmega6Q5R13Box.hok4
#print axioms LibAOmega6Q5R13Box.hok2
#print axioms LibAOmega6Q5R13Box.hok0
