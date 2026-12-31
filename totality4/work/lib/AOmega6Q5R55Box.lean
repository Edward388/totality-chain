/-
  lib/AOmega6Q5R55Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R55 above the chunks (93 inner nodes, 1 holes, 91 chunks in 6 modules, 113136 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R55C00
import lib.AOmega6Q5R55C01
import lib.AOmega6Q5R55C02
import lib.AOmega6Q5R55C03
import lib.AOmega6Q5R55C04
import lib.AOmega6Q5R55C05

set_option maxRecDepth 100000

namespace LibAOmega6Q5R55Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R55C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨168, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R55C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R55C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨168, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R55C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R55C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨168, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R55C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R55C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨168, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R55C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R55C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨168, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R55C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R55C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨168, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R55C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R55C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨168, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R55C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R55C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨168, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R55C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R55C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨168, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R55C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R55C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨168, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R55C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R55C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨168, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R55C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R55C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨168, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R55C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R55C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨168, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R55C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R55C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨168, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R55C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R55C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨168, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R55C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R55C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨168, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R55C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R55C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨168, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R55C00.ok33

def hc38 : HCert := HCert.base LibAOmega6Q5R55C00.c38
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨168, none, 1, none⟩] hc38 = true := base_okH LibAOmega6Q5R55C00.ok38

def hc42 : HCert := HCert.base LibAOmega6Q5R55C00.c42
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨227, (some 227), 1, none⟩] hc42 = true := base_okH LibAOmega6Q5R55C00.ok42

def hc44 : HCert := HCert.base LibAOmega6Q5R55C00.c44
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc44 = true := base_okH LibAOmega6Q5R55C00.ok44

def hc46 : HCert := HCert.base LibAOmega6Q5R55C00.c46
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc46 = true := base_okH LibAOmega6Q5R55C00.ok46

def hc48 : HCert := HCert.base LibAOmega6Q5R55C00.c48
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 1, (some 1)⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc48 = true := base_okH LibAOmega6Q5R55C00.ok48

def hc50 : HCert := HCert.base LibAOmega6Q5R55C00.c50
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 1, (some 1)⟩, ⟨228, none, 1, none⟩] hc50 = true := base_okH LibAOmega6Q5R55C00.ok50

def hc52 : HCert := HCert.base LibAOmega6Q5R55C00.c52
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q5R55C00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q5R55C00.c54
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q5R55C00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q5R55C00.c56
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q5R55C00.ok56

def hc58 : HCert := HCert.base LibAOmega6Q5R55C00.c58
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc58 = true := base_okH LibAOmega6Q5R55C00.ok58

def hc60 : HCert := HCert.base LibAOmega6Q5R55C00.c60
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc60 = true := base_okH LibAOmega6Q5R55C00.ok60

def hc62 : HCert := HCert.base LibAOmega6Q5R55C00.c62
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc62 = true := base_okH LibAOmega6Q5R55C00.ok62

def hc64 : HCert := HCert.base LibAOmega6Q5R55C00.c64
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc64 = true := base_okH LibAOmega6Q5R55C00.ok64

def hc66 : HCert := HCert.base LibAOmega6Q5R55C00.c66
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 2, (some 2)⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc66 = true := base_okH LibAOmega6Q5R55C00.ok66

def hc68 : HCert := HCert.base LibAOmega6Q5R55C00.c68
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 3, (some 3)⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc68 = true := base_okH LibAOmega6Q5R55C00.ok68

def hc70 : HCert := HCert.base LibAOmega6Q5R55C00.c70
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 2, (some 2)⟩, ⟨228, none, 1, none⟩] hc70 = true := base_okH LibAOmega6Q5R55C00.ok70

def hc72 : HCert := HCert.base LibAOmega6Q5R55C00.c72
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 3, (some 3)⟩, ⟨228, none, 1, none⟩] hc72 = true := base_okH LibAOmega6Q5R55C00.ok72

def hc74 : HCert := HCert.base LibAOmega6Q5R55C00.c74
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc74 = true := base_okH LibAOmega6Q5R55C00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q5R55C00.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R55C00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R55C00.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R55C00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R55C00.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R55C00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R55C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R55C00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R55C00.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 4, (some 4)⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R55C00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R55C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 5, (some 5)⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R55C00.ok86

def hc89 : HCert := HCert.base LibAOmega6Q5R55C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R55C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R55C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R55C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R55C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R55C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R55C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R55C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R55C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R55C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R55C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R55C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R55C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R55C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R55C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, (some 6)⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R55C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R55C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, (some 7)⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R55C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R55C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, (some 457), 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R55C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R55C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨458, (some 459), 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R55C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R55C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨460, (some 921), 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R55C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R55C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨922, (some 927), 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R55C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R55C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨928, (some 1857), 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R55C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R55C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1858, (some 1859), 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R55C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R55C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1860, (some 3721), 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R55C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R55C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3722, (some 3725), 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R55C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R55C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3726, (some 7453), 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R55C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R55C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7454, (some 7455), 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R55C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R55C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7456, (some 14913), 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R55C00.ok127

def hc128 : HCert := HCert.base LibAOmega6Q5R55C01.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨14914, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R55C01.ok128

def hc130 : HCert := HCert.base LibAOmega6Q5R55C01.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 5, (some 5)⟩, ⟨228, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R55C01.ok130

def hc132 : HCert := HCert.base LibAOmega6Q5R55C01.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R55C01.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R55C01.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R55C01.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R55C01.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R55C01.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R55C01.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R55C01.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R55C01.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R55C01.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R55C01.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R55C01.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R55C01.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R55C01.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R55C01.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, (some 6)⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R55C01.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R55C01.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, (some 7)⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R55C01.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R55C01.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 6, (some 6)⟩, ⟨228, none, 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R55C01.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R55C01.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 7, (some 7)⟩, ⟨228, none, 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R55C01.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R55C01.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨228, (some 457), 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R55C01.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R55C01.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨458, (some 459), 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R55C01.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R55C01.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨460, (some 921), 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R55C01.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R55C01.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨922, (some 927), 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R55C01.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R55C01.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨928, (some 1857), 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R55C01.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R55C01.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1858, (some 1859), 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R55C01.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R55C01.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1860, (some 3721), 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R55C01.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R55C01.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3722, (some 3725), 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R55C01.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R55C01.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3726, (some 7453), 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R55C01.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R55C01.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7454, (some 7455), 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R55C01.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R55C02.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7456, (some 14913), 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R55C02.ok174

def hc175 : HCert := HCert.base LibAOmega6Q5R55C03.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨14914, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R55C03.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R55C03.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨168, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R55C03.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R55C04.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨168, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R55C04.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R55C04.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨168, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R55C04.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R55C04.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨168, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R55C04.ok183

def hc184 : HCert := HCert.base LibAOmega6Q5R55C05.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨233, none, 1, none⟩, ⟨168, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R55C05.ok184

def hc36 : HCert := HCert.hole
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨223, none, 1, none⟩] hc36 = true := hole_okH (by decide)

def hc35 : HCert := HCert.tight 4 hc36
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨168, none, 1, none⟩] hc35 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨168, none, 1, none⟩] 4 hc36 (by decide) hok36

def hc126 : HCert := HCert.splitP 5 14913 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7456, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7456, none, 1, none⟩] 5 14913 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 5 7455 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7454, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨7454, none, 1, none⟩] 5 7455 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 5 7453 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3726, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3726, none, 1, none⟩] 5 7453 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 5 3725 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3722, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨3722, none, 1, none⟩] 5 3725 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 5 3721 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1860, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1860, none, 1, none⟩] 5 3721 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 5 1859 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1858, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨1858, none, 1, none⟩] 5 1859 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 5 1857 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨928, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨928, none, 1, none⟩] 5 1857 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 5 927 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨922, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨922, none, 1, none⟩] 5 927 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 5 921 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨460, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨460, none, 1, none⟩] 5 921 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 5 459 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨458, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨458, none, 1, none⟩] 5 459 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 5 457 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 5 457 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitE 3 7 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc104 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 3 7 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitE 3 6 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc102 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 3 6 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitE 2 7 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc100 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 2 7 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitE 2 6 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc98 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 2 6 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitE 1 7 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc96 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 1 7 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitE 1 6 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc94 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 1 6 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitE 0 7 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc92 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 0 7 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitE 0 6 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc90 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 0 6 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitE 1 5 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] hc88 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, (some 4)⟩, ⟨228, none, 1, none⟩] 1 5 hc89 hc90 (by decide) hok89 hok90

def hc173 : HCert := HCert.splitP 5 14913 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7456, none, 1, none⟩] hc173 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7456, none, 1, none⟩] 5 14913 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitP 5 7455 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7454, none, 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨7454, none, 1, none⟩] 5 7455 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitP 5 7453 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3726, none, 1, none⟩] hc169 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3726, none, 1, none⟩] 5 7453 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitP 5 3725 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3722, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨3722, none, 1, none⟩] 5 3725 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 5 3721 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1860, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1860, none, 1, none⟩] 5 3721 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 5 1859 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1858, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨1858, none, 1, none⟩] 5 1859 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 5 1857 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨928, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨928, none, 1, none⟩] 5 1857 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitP 5 927 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨922, none, 1, none⟩] hc159 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨922, none, 1, none⟩] 5 927 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 5 921 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨460, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨460, none, 1, none⟩] 5 921 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 5 459 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨458, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨458, none, 1, none⟩] 5 459 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 5 457 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨228, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 8, none⟩, ⟨228, none, 1, none⟩] 5 457 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitE 4 7 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 7, none⟩, ⟨228, none, 1, none⟩] hc151 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 7, none⟩, ⟨228, none, 1, none⟩] 4 7 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitE 4 6 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc149 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 4 6 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitE 3 7 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc147 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 3 7 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitE 3 6 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc145 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 3 6 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitE 2 7 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc143 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 2 7 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitE 2 6 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc141 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 2 6 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitE 1 7 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc139 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 1 7 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitE 1 6 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc137 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 1 6 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitE 0 7 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc135 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 0 7 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitE 0 6 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc133 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 0 6 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitE 1 5 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] hc131 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 6, none⟩, ⟨228, none, 1, none⟩] 1 5 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitE 4 5 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 5, none⟩, ⟨228, none, 1, none⟩] hc129 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 5, none⟩, ⟨228, none, 1, none⟩] 4 5 hc130 hc131 (by decide) hok130 hok131

def hc87 : HCert := HCert.splitE 4 4 hc88 hc129
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc87 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 4 4 hc88 hc129 (by decide) hok88 hok129

def hc85 : HCert := HCert.splitE 3 5 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 5, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc85 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 5, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 3 5 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitE 3 4 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc83 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 3 4 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitE 2 5 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc81 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 2 5 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitE 2 4 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc79 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 2 4 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitE 1 4 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc77 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 1 4 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitE 0 5 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc75 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 0 5 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitE 0 4 hc74 hc75
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] hc73 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 4, none⟩, ⟨228, none, 1, none⟩] 0 4 hc74 hc75 (by decide) hok74 hok75

def hc71 : HCert := HCert.splitE 4 3 hc72 hc73
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 3, none⟩, ⟨228, none, 1, none⟩] hc71 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 3, none⟩, ⟨228, none, 1, none⟩] 4 3 hc72 hc73 (by decide) hok72 hok73

def hc69 : HCert := HCert.splitE 4 2 hc70 hc71
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc69 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 4 2 hc70 hc71 (by decide) hok70 hok71

def hc67 : HCert := HCert.splitE 3 3 hc68 hc69
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 3, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc67 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 3, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 3 3 hc68 hc69 (by decide) hok68 hok69

def hc65 : HCert := HCert.splitE 3 2 hc66 hc67
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc65 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 3 2 hc66 hc67 (by decide) hok66 hok67

def hc63 : HCert := HCert.splitE 2 3 hc64 hc65
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc63 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 2 3 hc64 hc65 (by decide) hok64 hok65

def hc61 : HCert := HCert.splitE 2 2 hc62 hc63
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc61 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 2 2 hc62 hc63 (by decide) hok62 hok63

def hc59 : HCert := HCert.splitE 1 3 hc60 hc61
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc59 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 1 3 hc60 hc61 (by decide) hok60 hok61

def hc57 : HCert := HCert.splitE 1 2 hc58 hc59
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc57 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 1 2 hc58 hc59 (by decide) hok58 hok59

def hc55 : HCert := HCert.splitE 0 3 hc56 hc57
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc55 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 0 3 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitE 0 2 hc54 hc55
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc53 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 0 2 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitE 1 1 hc52 hc53
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] hc51 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 2, none⟩, ⟨228, none, 1, none⟩] 1 1 hc52 hc53 (by decide) hok52 hok53

def hc49 : HCert := HCert.splitE 4 1 hc50 hc51
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc49 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] 4 1 hc50 hc51 (by decide) hok50 hok51

def hc47 : HCert := HCert.splitE 3 1 hc48 hc49
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc47 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] 3 1 hc48 hc49 (by decide) hok48 hok49

def hc45 : HCert := HCert.splitE 2 1 hc46 hc47
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc45 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] 2 1 hc46 hc47 (by decide) hok46 hok47

def hc43 : HCert := HCert.splitE 0 1 hc44 hc45
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] hc43 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨228, none, 1, none⟩] 0 1 hc44 hc45 (by decide) hok44 hok45

def hc41 : HCert := HCert.splitP 5 227 hc42 hc43
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨227, none, 1, none⟩] hc41 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨227, none, 1, none⟩] 5 227 hc42 hc43 (by decide) hok42 hok43

def hc40 : HCert := HCert.tight 4 hc41
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨168, none, 1, none⟩] hc40 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨168, none, 1, none⟩] 4 hc41 (by decide) hok41

def hc182 : HCert := HCert.splitP 4 232 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, none, 1, none⟩, ⟨168, none, 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 232 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitP 4 231 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, none, 1, none⟩, ⟨168, none, 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 231 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 4 228 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, none, 1, none⟩, ⟨168, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 228 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 4 227 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, none, 1, none⟩, ⟨168, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 227 hc177 hc178 (by decide) hok177 hok178

def hc39 : HCert := HCert.splitP 4 226 hc40 hc176
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, none, 1, none⟩, ⟨168, none, 1, none⟩] hc39 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 226 hc40 hc176 (by decide) hok40 hok176

def hc37 : HCert := HCert.splitP 4 225 hc38 hc39
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, none, 1, none⟩, ⟨168, none, 1, none⟩] hc37 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 225 hc38 hc39 (by decide) hok38 hok39

def hc34 : HCert := HCert.splitP 4 222 hc35 hc37
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, none, 1, none⟩, ⟨168, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 222 hc35 hc37 (by decide) hok35 hok37

def hc32 : HCert := HCert.splitP 4 221 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, none, 1, none⟩, ⟨168, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 221 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 210 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, none, 1, none⟩, ⟨168, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 210 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 209 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, none, 1, none⟩, ⟨168, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 209 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 198 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, none, 1, none⟩, ⟨168, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 198 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 197 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, none, 1, none⟩, ⟨168, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 197 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 196 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, none, 1, none⟩, ⟨168, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 196 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 195 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, none, 1, none⟩, ⟨168, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 195 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 192 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, none, 1, none⟩, ⟨168, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 192 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 191 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, none, 1, none⟩, ⟨168, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 191 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 190 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, none, 1, none⟩, ⟨168, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 190 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 189 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, none, 1, none⟩, ⟨168, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 189 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 180 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, none, 1, none⟩, ⟨168, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 180 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 179 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, none, 1, none⟩, ⟨168, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 179 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 178 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, none, 1, none⟩, ⟨168, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 178 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 177 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, none, 1, none⟩, ⟨168, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 177 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 172 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, none, 1, none⟩, ⟨168, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 172 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 171 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 171 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R55Box

#print axioms LibAOmega6Q5R55Box.cert_ok

#print axioms LibAOmega6Q5R55Box.hok1
#print axioms LibAOmega6Q5R55Box.hok3
#print axioms LibAOmega6Q5R55Box.hok5
#print axioms LibAOmega6Q5R55Box.hok7
#print axioms LibAOmega6Q5R55Box.hok9
#print axioms LibAOmega6Q5R55Box.hok11
#print axioms LibAOmega6Q5R55Box.hok13
#print axioms LibAOmega6Q5R55Box.hok15
#print axioms LibAOmega6Q5R55Box.hok17
#print axioms LibAOmega6Q5R55Box.hok19
#print axioms LibAOmega6Q5R55Box.hok21
#print axioms LibAOmega6Q5R55Box.hok23
#print axioms LibAOmega6Q5R55Box.hok25
#print axioms LibAOmega6Q5R55Box.hok27
#print axioms LibAOmega6Q5R55Box.hok29
#print axioms LibAOmega6Q5R55Box.hok31
#print axioms LibAOmega6Q5R55Box.hok33
#print axioms LibAOmega6Q5R55Box.hok38
#print axioms LibAOmega6Q5R55Box.hok42
#print axioms LibAOmega6Q5R55Box.hok44
#print axioms LibAOmega6Q5R55Box.hok46
#print axioms LibAOmega6Q5R55Box.hok48
#print axioms LibAOmega6Q5R55Box.hok50
#print axioms LibAOmega6Q5R55Box.hok52
#print axioms LibAOmega6Q5R55Box.hok54
#print axioms LibAOmega6Q5R55Box.hok56
#print axioms LibAOmega6Q5R55Box.hok58
#print axioms LibAOmega6Q5R55Box.hok60
#print axioms LibAOmega6Q5R55Box.hok62
#print axioms LibAOmega6Q5R55Box.hok64
#print axioms LibAOmega6Q5R55Box.hok66
#print axioms LibAOmega6Q5R55Box.hok68
#print axioms LibAOmega6Q5R55Box.hok70
#print axioms LibAOmega6Q5R55Box.hok72
#print axioms LibAOmega6Q5R55Box.hok74
#print axioms LibAOmega6Q5R55Box.hok76
#print axioms LibAOmega6Q5R55Box.hok78
#print axioms LibAOmega6Q5R55Box.hok80
#print axioms LibAOmega6Q5R55Box.hok82
#print axioms LibAOmega6Q5R55Box.hok84
#print axioms LibAOmega6Q5R55Box.hok86
#print axioms LibAOmega6Q5R55Box.hok89
#print axioms LibAOmega6Q5R55Box.hok91
#print axioms LibAOmega6Q5R55Box.hok93
#print axioms LibAOmega6Q5R55Box.hok95
#print axioms LibAOmega6Q5R55Box.hok97
#print axioms LibAOmega6Q5R55Box.hok99
#print axioms LibAOmega6Q5R55Box.hok101
#print axioms LibAOmega6Q5R55Box.hok103
#print axioms LibAOmega6Q5R55Box.hok105
#print axioms LibAOmega6Q5R55Box.hok107
#print axioms LibAOmega6Q5R55Box.hok109
#print axioms LibAOmega6Q5R55Box.hok111
#print axioms LibAOmega6Q5R55Box.hok113
#print axioms LibAOmega6Q5R55Box.hok115
#print axioms LibAOmega6Q5R55Box.hok117
#print axioms LibAOmega6Q5R55Box.hok119
#print axioms LibAOmega6Q5R55Box.hok121
#print axioms LibAOmega6Q5R55Box.hok123
#print axioms LibAOmega6Q5R55Box.hok125
#print axioms LibAOmega6Q5R55Box.hok127
#print axioms LibAOmega6Q5R55Box.hok128
#print axioms LibAOmega6Q5R55Box.hok130
#print axioms LibAOmega6Q5R55Box.hok132
#print axioms LibAOmega6Q5R55Box.hok134
#print axioms LibAOmega6Q5R55Box.hok136
#print axioms LibAOmega6Q5R55Box.hok138
#print axioms LibAOmega6Q5R55Box.hok140
#print axioms LibAOmega6Q5R55Box.hok142
#print axioms LibAOmega6Q5R55Box.hok144
#print axioms LibAOmega6Q5R55Box.hok146
#print axioms LibAOmega6Q5R55Box.hok148
#print axioms LibAOmega6Q5R55Box.hok150
#print axioms LibAOmega6Q5R55Box.hok152
#print axioms LibAOmega6Q5R55Box.hok154
#print axioms LibAOmega6Q5R55Box.hok156
#print axioms LibAOmega6Q5R55Box.hok158
#print axioms LibAOmega6Q5R55Box.hok160
#print axioms LibAOmega6Q5R55Box.hok162
#print axioms LibAOmega6Q5R55Box.hok164
#print axioms LibAOmega6Q5R55Box.hok166
#print axioms LibAOmega6Q5R55Box.hok168
#print axioms LibAOmega6Q5R55Box.hok170
#print axioms LibAOmega6Q5R55Box.hok172
#print axioms LibAOmega6Q5R55Box.hok174
#print axioms LibAOmega6Q5R55Box.hok175
#print axioms LibAOmega6Q5R55Box.hok177
#print axioms LibAOmega6Q5R55Box.hok179
#print axioms LibAOmega6Q5R55Box.hok181
#print axioms LibAOmega6Q5R55Box.hok183
#print axioms LibAOmega6Q5R55Box.hok184
#print axioms LibAOmega6Q5R55Box.hok36
#print axioms LibAOmega6Q5R55Box.hok35
#print axioms LibAOmega6Q5R55Box.hok126
#print axioms LibAOmega6Q5R55Box.hok124
#print axioms LibAOmega6Q5R55Box.hok122
#print axioms LibAOmega6Q5R55Box.hok120
#print axioms LibAOmega6Q5R55Box.hok118
#print axioms LibAOmega6Q5R55Box.hok116
#print axioms LibAOmega6Q5R55Box.hok114
#print axioms LibAOmega6Q5R55Box.hok112
#print axioms LibAOmega6Q5R55Box.hok110
#print axioms LibAOmega6Q5R55Box.hok108
#print axioms LibAOmega6Q5R55Box.hok106
#print axioms LibAOmega6Q5R55Box.hok104
#print axioms LibAOmega6Q5R55Box.hok102
#print axioms LibAOmega6Q5R55Box.hok100
#print axioms LibAOmega6Q5R55Box.hok98
#print axioms LibAOmega6Q5R55Box.hok96
#print axioms LibAOmega6Q5R55Box.hok94
#print axioms LibAOmega6Q5R55Box.hok92
#print axioms LibAOmega6Q5R55Box.hok90
#print axioms LibAOmega6Q5R55Box.hok88
#print axioms LibAOmega6Q5R55Box.hok173
#print axioms LibAOmega6Q5R55Box.hok171
#print axioms LibAOmega6Q5R55Box.hok169
#print axioms LibAOmega6Q5R55Box.hok167
#print axioms LibAOmega6Q5R55Box.hok165
#print axioms LibAOmega6Q5R55Box.hok163
#print axioms LibAOmega6Q5R55Box.hok161
#print axioms LibAOmega6Q5R55Box.hok159
#print axioms LibAOmega6Q5R55Box.hok157
#print axioms LibAOmega6Q5R55Box.hok155
#print axioms LibAOmega6Q5R55Box.hok153
#print axioms LibAOmega6Q5R55Box.hok151
#print axioms LibAOmega6Q5R55Box.hok149
#print axioms LibAOmega6Q5R55Box.hok147
#print axioms LibAOmega6Q5R55Box.hok145
#print axioms LibAOmega6Q5R55Box.hok143
#print axioms LibAOmega6Q5R55Box.hok141
#print axioms LibAOmega6Q5R55Box.hok139
#print axioms LibAOmega6Q5R55Box.hok137
#print axioms LibAOmega6Q5R55Box.hok135
#print axioms LibAOmega6Q5R55Box.hok133
#print axioms LibAOmega6Q5R55Box.hok131
#print axioms LibAOmega6Q5R55Box.hok129
#print axioms LibAOmega6Q5R55Box.hok87
#print axioms LibAOmega6Q5R55Box.hok85
#print axioms LibAOmega6Q5R55Box.hok83
#print axioms LibAOmega6Q5R55Box.hok81
#print axioms LibAOmega6Q5R55Box.hok79
#print axioms LibAOmega6Q5R55Box.hok77
#print axioms LibAOmega6Q5R55Box.hok75
#print axioms LibAOmega6Q5R55Box.hok73
#print axioms LibAOmega6Q5R55Box.hok71
#print axioms LibAOmega6Q5R55Box.hok69
#print axioms LibAOmega6Q5R55Box.hok67
#print axioms LibAOmega6Q5R55Box.hok65
#print axioms LibAOmega6Q5R55Box.hok63
#print axioms LibAOmega6Q5R55Box.hok61
#print axioms LibAOmega6Q5R55Box.hok59
#print axioms LibAOmega6Q5R55Box.hok57
#print axioms LibAOmega6Q5R55Box.hok55
#print axioms LibAOmega6Q5R55Box.hok53
#print axioms LibAOmega6Q5R55Box.hok51
#print axioms LibAOmega6Q5R55Box.hok49
#print axioms LibAOmega6Q5R55Box.hok47
#print axioms LibAOmega6Q5R55Box.hok45
#print axioms LibAOmega6Q5R55Box.hok43
#print axioms LibAOmega6Q5R55Box.hok41
#print axioms LibAOmega6Q5R55Box.hok40
#print axioms LibAOmega6Q5R55Box.hok182
#print axioms LibAOmega6Q5R55Box.hok180
#print axioms LibAOmega6Q5R55Box.hok178
#print axioms LibAOmega6Q5R55Box.hok176
#print axioms LibAOmega6Q5R55Box.hok39
#print axioms LibAOmega6Q5R55Box.hok37
#print axioms LibAOmega6Q5R55Box.hok34
#print axioms LibAOmega6Q5R55Box.hok32
#print axioms LibAOmega6Q5R55Box.hok30
#print axioms LibAOmega6Q5R55Box.hok28
#print axioms LibAOmega6Q5R55Box.hok26
#print axioms LibAOmega6Q5R55Box.hok24
#print axioms LibAOmega6Q5R55Box.hok22
#print axioms LibAOmega6Q5R55Box.hok20
#print axioms LibAOmega6Q5R55Box.hok18
#print axioms LibAOmega6Q5R55Box.hok16
#print axioms LibAOmega6Q5R55Box.hok14
#print axioms LibAOmega6Q5R55Box.hok12
#print axioms LibAOmega6Q5R55Box.hok10
#print axioms LibAOmega6Q5R55Box.hok8
#print axioms LibAOmega6Q5R55Box.hok6
#print axioms LibAOmega6Q5R55Box.hok4
#print axioms LibAOmega6Q5R55Box.hok2
#print axioms LibAOmega6Q5R55Box.hok0
