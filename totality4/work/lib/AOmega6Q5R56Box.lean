/-
  lib/AOmega6Q5R56Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R56 above the chunks (94 inner nodes, 0 holes, 94 chunks in 11 modules, 202564 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R56C00
import lib.AOmega6Q5R56C01
import lib.AOmega6Q5R56C02
import lib.AOmega6Q5R56C03
import lib.AOmega6Q5R56C04
import lib.AOmega6Q5R56C05
import lib.AOmega6Q5R56C06
import lib.AOmega6Q5R56C07
import lib.AOmega6Q5R56C08
import lib.AOmega6Q5R56C09
import lib.AOmega6Q5R56C10

set_option maxRecDepth 100000

namespace LibAOmega6Q5R56Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R56C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨192, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R56C00.ok1

def hc5 : HCert := HCert.base LibAOmega6Q5R56C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, (some 195), 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R56C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R56C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R56C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R56C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R56C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R56C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 1, (some 1)⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R56C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R56C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R56C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R56C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, (some 1)⟩, ⟨196, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R56C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R56C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R56C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R56C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R56C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R56C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R56C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R56C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R56C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R56C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R56C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R56C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R56C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R56C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 2, (some 2)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R56C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R56C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 3, (some 3)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R56C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R56C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 2, (some 2)⟩, ⟨196, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R56C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R56C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 3, (some 3)⟩, ⟨196, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R56C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R56C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R56C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R56C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R56C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R56C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R56C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R56C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R56C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R56C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R56C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R56C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 4, (some 4)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R56C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R56C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 5, (some 5)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R56C00.ok49

def hc52 : HCert := HCert.base LibAOmega6Q5R56C00.c52
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q5R56C00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q5R56C00.c54
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q5R56C00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q5R56C00.c56
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q5R56C00.ok56

def hc58 : HCert := HCert.base LibAOmega6Q5R56C00.c58
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc58 = true := base_okH LibAOmega6Q5R56C00.ok58

def hc60 : HCert := HCert.base LibAOmega6Q5R56C00.c60
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc60 = true := base_okH LibAOmega6Q5R56C00.ok60

def hc62 : HCert := HCert.base LibAOmega6Q5R56C00.c62
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc62 = true := base_okH LibAOmega6Q5R56C00.ok62

def hc64 : HCert := HCert.base LibAOmega6Q5R56C00.c64
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc64 = true := base_okH LibAOmega6Q5R56C00.ok64

def hc66 : HCert := HCert.base LibAOmega6Q5R56C00.c66
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, (some 6)⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc66 = true := base_okH LibAOmega6Q5R56C00.ok66

def hc68 : HCert := HCert.base LibAOmega6Q5R56C00.c68
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, (some 7)⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc68 = true := base_okH LibAOmega6Q5R56C00.ok68

def hc70 : HCert := HCert.base LibAOmega6Q5R56C00.c70
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, (some 393), 1, none⟩] hc70 = true := base_okH LibAOmega6Q5R56C00.ok70

def hc72 : HCert := HCert.base LibAOmega6Q5R56C00.c72
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨394, (some 395), 1, none⟩] hc72 = true := base_okH LibAOmega6Q5R56C00.ok72

def hc74 : HCert := HCert.base LibAOmega6Q5R56C00.c74
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨396, (some 793), 1, none⟩] hc74 = true := base_okH LibAOmega6Q5R56C00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q5R56C00.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨794, (some 795), 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R56C00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R56C00.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨796, (some 1593), 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R56C00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R56C00.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1594, (some 1595), 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R56C00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R56C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1596, (some 3193), 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R56C00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R56C00.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3194, (some 3201), 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R56C00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R56C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3202, (some 6405), 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R56C00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R56C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6406, (some 6419), 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R56C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R56C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6420, (some 12841), 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R56C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R56C00.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12842, (some 12851), 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R56C00.ok92

def hc96 : HCert := HCert.base LibAOmega6Q5R56C00.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, (some 19277), 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R56C00.ok96

def hc97 : HCert := HCert.base LibAOmega6Q5R56C01.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨19278, (some 25702), 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R56C01.ok97

def hc98 : HCert := HCert.base LibAOmega6Q5R56C01.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25703, (some 25705), 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R56C01.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R56C01.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25706, (some 25715), 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R56C01.ok100

def hc106 : HCert := HCert.base LibAOmega6Q5R56C02.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 32142), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R56C02.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R56C02.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32143, (some 32157), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R56C02.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R56C03.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32158, (some 35363), 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R56C03.ok110

def hc111 : HCert := HCert.base LibAOmega6Q5R56C04.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨35364, (some 38568), 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R56C04.ok111

def hc112 : HCert := HCert.base LibAOmega6Q5R56C04.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨38569, (some 38573), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R56C04.ok112

def hc113 : HCert := HCert.base LibAOmega6Q5R56C04.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨38574, (some 51430), 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R56C04.ok113

def hc114 : HCert := HCert.base LibAOmega6Q5R56C04.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨51431, (some 51433), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R56C04.ok114

def hc115 : HCert := HCert.base LibAOmega6Q5R56C04.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨51434, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R56C04.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R56C04.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R56C04.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R56C04.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, (some 5)⟩, ⟨196, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R56C04.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R56C04.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R56C04.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R56C04.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R56C04.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R56C04.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R56C04.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R56C04.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R56C04.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R56C04.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R56C04.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R56C04.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R56C04.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R56C04.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, (some 6)⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R56C04.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R56C04.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, (some 7)⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R56C04.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R56C04.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 6, (some 6)⟩, ⟨196, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R56C04.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R56C04.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 7, (some 7)⟩, ⟨196, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R56C04.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R56C04.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨196, (some 393), 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R56C04.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R56C04.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨394, (some 395), 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R56C04.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R56C04.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨396, (some 793), 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R56C04.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R56C04.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨794, (some 795), 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R56C04.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R56C04.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨796, (some 1593), 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R56C04.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R56C04.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1594, (some 1595), 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R56C04.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R56C04.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1596, (some 3193), 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R56C04.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R56C04.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3194, (some 3201), 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R56C04.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R56C04.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3202, (some 6405), 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R56C04.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R56C04.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6406, (some 6419), 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R56C04.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R56C04.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6420, (some 12841), 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R56C04.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R56C04.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12842, (some 12851), 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R56C04.ok163

def hc167 : HCert := HCert.base LibAOmega6Q5R56C05.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, (some 19277), 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R56C05.ok167

def hc168 : HCert := HCert.base LibAOmega6Q5R56C06.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨19278, (some 25702), 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R56C06.ok168

def hc169 : HCert := HCert.base LibAOmega6Q5R56C06.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25703, (some 25705), 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R56C06.ok169

def hc171 : HCert := HCert.base LibAOmega6Q5R56C06.c171
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25706, (some 25715), 1, none⟩] hc171 = true := base_okH LibAOmega6Q5R56C06.ok171

def hc177 : HCert := HCert.base LibAOmega6Q5R56C07.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 32142), 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R56C07.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R56C07.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32143, (some 32157), 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R56C07.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R56C08.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32158, (some 35363), 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R56C08.ok181

def hc182 : HCert := HCert.base LibAOmega6Q5R56C09.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨35364, (some 38568), 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R56C09.ok182

def hc183 : HCert := HCert.base LibAOmega6Q5R56C09.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨38569, (some 38573), 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R56C09.ok183

def hc184 : HCert := HCert.base LibAOmega6Q5R56C09.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨38574, (some 51430), 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R56C09.ok184

def hc185 : HCert := HCert.base LibAOmega6Q5R56C09.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨51431, (some 51433), 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R56C09.ok185

def hc186 : HCert := HCert.base LibAOmega6Q5R56C09.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨51434, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R56C09.ok186

def hc187 : HCert := HCert.base LibAOmega6Q5R56C10.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨193, none, 1, none⟩, ⟨192, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R56C10.ok187

def hc95 : HCert := HCert.splitP 5 19277 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, (some 25702), 1, none⟩] hc95 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, (some 25702), 1, none⟩] 5 19277 hc96 hc97 (by decide) hok96 hok97

def hc94 : HCert := HCert.splitP 5 25702 hc95 hc98
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, (some 25705), 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, (some 25705), 1, none⟩] 5 25702 hc95 hc98 (by decide) hok95 hok98

def hc109 : HCert := HCert.splitP 5 35363 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32158, (some 38568), 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32158, (some 38568), 1, none⟩] 5 35363 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 5 32157 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32143, (some 38568), 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨32143, (some 38568), 1, none⟩] 5 32157 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 32142 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 38568), 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 38568), 1, none⟩] 5 32142 hc106 hc107 (by decide) hok106 hok107

def hc104 : HCert := HCert.splitP 5 38568 hc105 hc112
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 38573), 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 38573), 1, none⟩] 5 38568 hc105 hc112 (by decide) hok105 hok112

def hc103 : HCert := HCert.splitP 5 38573 hc104 hc113
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 51430), 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 51430), 1, none⟩] 5 38573 hc104 hc113 (by decide) hok104 hok113

def hc102 : HCert := HCert.splitP 5 51430 hc103 hc114
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 51433), 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, (some 51433), 1, none⟩] 5 51430 hc103 hc114 (by decide) hok103 hok114

def hc101 : HCert := HCert.splitP 5 51433 hc102 hc115
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25716, none, 1, none⟩] 5 51433 hc102 hc115 (by decide) hok102 hok115

def hc99 : HCert := HCert.splitP 5 25715 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25706, none, 1, none⟩] hc99 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨25706, none, 1, none⟩] 5 25715 hc100 hc101 (by decide) hok100 hok101

def hc93 : HCert := HCert.splitP 5 25705 hc94 hc99
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, none, 1, none⟩] hc93 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12852, none, 1, none⟩] 5 25705 hc94 hc99 (by decide) hok94 hok99

def hc91 : HCert := HCert.splitP 5 12851 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12842, none, 1, none⟩] hc91 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨12842, none, 1, none⟩] 5 12851 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitP 5 12841 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6420, none, 1, none⟩] hc89 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6420, none, 1, none⟩] 5 12841 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitP 5 6419 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6406, none, 1, none⟩] hc87 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨6406, none, 1, none⟩] 5 6419 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitP 5 6405 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3202, none, 1, none⟩] hc85 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3202, none, 1, none⟩] 5 6405 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitP 5 3201 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3194, none, 1, none⟩] hc83 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨3194, none, 1, none⟩] 5 3201 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitP 5 3193 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1596, none, 1, none⟩] hc81 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1596, none, 1, none⟩] 5 3193 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitP 5 1595 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1594, none, 1, none⟩] hc79 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨1594, none, 1, none⟩] 5 1595 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitP 5 1593 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨796, none, 1, none⟩] hc77 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨796, none, 1, none⟩] 5 1593 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitP 5 795 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨794, none, 1, none⟩] hc75 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨794, none, 1, none⟩] 5 795 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitP 5 793 hc74 hc75
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨396, none, 1, none⟩] hc73 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨396, none, 1, none⟩] 5 793 hc74 hc75 (by decide) hok74 hok75

def hc71 : HCert := HCert.splitP 5 395 hc72 hc73
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨394, none, 1, none⟩] hc71 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨394, none, 1, none⟩] 5 395 hc72 hc73 (by decide) hok72 hok73

def hc69 : HCert := HCert.splitP 5 393 hc70 hc71
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc69 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 5 393 hc70 hc71 (by decide) hok70 hok71

def hc67 : HCert := HCert.splitE 3 7 hc68 hc69
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc67 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 3 7 hc68 hc69 (by decide) hok68 hok69

def hc65 : HCert := HCert.splitE 3 6 hc66 hc67
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc65 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 3 6 hc66 hc67 (by decide) hok66 hok67

def hc63 : HCert := HCert.splitE 2 7 hc64 hc65
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc63 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 2 7 hc64 hc65 (by decide) hok64 hok65

def hc61 : HCert := HCert.splitE 2 6 hc62 hc63
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc61 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 2 6 hc62 hc63 (by decide) hok62 hok63

def hc59 : HCert := HCert.splitE 1 7 hc60 hc61
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc59 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 1 7 hc60 hc61 (by decide) hok60 hok61

def hc57 : HCert := HCert.splitE 1 6 hc58 hc59
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc57 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 1 6 hc58 hc59 (by decide) hok58 hok59

def hc55 : HCert := HCert.splitE 0 7 hc56 hc57
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc55 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 0 7 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitE 0 6 hc54 hc55
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc53 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 0 6 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitE 1 5 hc52 hc53
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] hc51 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩] 1 5 hc52 hc53 (by decide) hok52 hok53

def hc166 : HCert := HCert.splitP 5 19277 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, (some 25702), 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, (some 25702), 1, none⟩] 5 19277 hc167 hc168 (by decide) hok167 hok168

def hc165 : HCert := HCert.splitP 5 25702 hc166 hc169
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, (some 25705), 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, (some 25705), 1, none⟩] 5 25702 hc166 hc169 (by decide) hok166 hok169

def hc180 : HCert := HCert.splitP 5 35363 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32158, (some 38568), 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32158, (some 38568), 1, none⟩] 5 35363 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 5 32157 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32143, (some 38568), 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨32143, (some 38568), 1, none⟩] 5 32157 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 5 32142 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 38568), 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 38568), 1, none⟩] 5 32142 hc177 hc178 (by decide) hok177 hok178

def hc175 : HCert := HCert.splitP 5 38568 hc176 hc183
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 38573), 1, none⟩] hc175 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 38573), 1, none⟩] 5 38568 hc176 hc183 (by decide) hok176 hok183

def hc174 : HCert := HCert.splitP 5 38573 hc175 hc184
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 51430), 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 51430), 1, none⟩] 5 38573 hc175 hc184 (by decide) hok175 hok184

def hc173 : HCert := HCert.splitP 5 51430 hc174 hc185
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 51433), 1, none⟩] hc173 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, (some 51433), 1, none⟩] 5 51430 hc174 hc185 (by decide) hok174 hok185

def hc172 : HCert := HCert.splitP 5 51433 hc173 hc186
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, none, 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25716, none, 1, none⟩] 5 51433 hc173 hc186 (by decide) hok173 hok186

def hc170 : HCert := HCert.splitP 5 25715 hc171 hc172
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25706, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨25706, none, 1, none⟩] 5 25715 hc171 hc172 (by decide) hok171 hok172

def hc164 : HCert := HCert.splitP 5 25705 hc165 hc170
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12852, none, 1, none⟩] 5 25705 hc165 hc170 (by decide) hok165 hok170

def hc162 : HCert := HCert.splitP 5 12851 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12842, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨12842, none, 1, none⟩] 5 12851 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 5 12841 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6420, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6420, none, 1, none⟩] 5 12841 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 5 6419 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6406, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨6406, none, 1, none⟩] 5 6419 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 5 6405 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3202, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3202, none, 1, none⟩] 5 6405 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 5 3201 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3194, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨3194, none, 1, none⟩] 5 3201 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 5 3193 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1596, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1596, none, 1, none⟩] 5 3193 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 5 1595 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1594, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨1594, none, 1, none⟩] 5 1595 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 5 1593 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨796, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨796, none, 1, none⟩] 5 1593 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 5 795 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨794, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨794, none, 1, none⟩] 5 795 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 5 793 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨396, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨396, none, 1, none⟩] 5 793 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 5 395 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨394, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨394, none, 1, none⟩] 5 395 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 5 393 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨196, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 8, none⟩, ⟨196, none, 1, none⟩] 5 393 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitE 4 7 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 7, none⟩, ⟨196, none, 1, none⟩] hc138 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 7, none⟩, ⟨196, none, 1, none⟩] 4 7 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitE 4 6 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc136 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 4 6 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitE 3 7 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc134 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 3 7 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitE 3 6 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc132 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 3 6 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitE 2 7 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc130 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 2 7 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitE 2 6 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc128 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 2 6 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitE 1 7 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc126 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 1 7 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitE 1 6 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc124 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 1 6 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitE 0 7 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc122 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 0 7 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitE 0 6 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] hc120 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩] 0 6 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitE 4 5 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩] hc118 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩] 4 5 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitE 1 5 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩] hc116 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩] 1 5 hc117 hc118 (by decide) hok117 hok118

def hc50 : HCert := HCert.splitE 4 4 hc51 hc116
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc50 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 4 4 hc51 hc116 (by decide) hok51 hok116

def hc48 : HCert := HCert.splitE 3 5 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc48 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 3 5 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitE 3 4 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc46 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 3 4 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitE 2 5 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc44 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 2 5 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitE 2 4 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc42 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 2 4 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitE 1 4 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc40 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 1 4 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitE 0 5 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc38 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 0 5 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitE 0 4 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] hc36 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩] 0 4 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitE 4 3 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩] hc34 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩] 4 3 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitE 4 2 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc32 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 4 2 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitE 3 3 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc30 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 3 3 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitE 3 2 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc28 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 3 2 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitE 2 3 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc26 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 2 3 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitE 2 2 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc24 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 2 2 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitE 1 3 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc22 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 1 3 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitE 1 2 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc20 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 1 2 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitE 0 3 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc18 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 0 3 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitE 0 2 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] hc16 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩] 0 2 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitE 4 1 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc14 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] 4 1 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitE 1 1 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc12 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] 1 1 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitE 3 1 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc10 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] 3 1 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitE 2 1 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc8 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] 2 1 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitE 0 1 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] hc6 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩] 0 1 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 5 195 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩] 5 195 hc5 hc6 (by decide) hok5 hok6

def hc3 : HCert := HCert.tight 4 hc4
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨192, none, 1, none⟩] hc3 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨192, none, 1, none⟩] 4 hc4 (by decide) hok4

def hc2 : HCert := HCert.splitP 4 192 hc3 hc187
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 192 hc3 hc187 (by decide) hok3 hok187

def hc0 : HCert := HCert.splitP 4 191 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 191 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R56Box

#print axioms LibAOmega6Q5R56Box.cert_ok

#print axioms LibAOmega6Q5R56Box.hok1
#print axioms LibAOmega6Q5R56Box.hok5
#print axioms LibAOmega6Q5R56Box.hok7
#print axioms LibAOmega6Q5R56Box.hok9
#print axioms LibAOmega6Q5R56Box.hok11
#print axioms LibAOmega6Q5R56Box.hok13
#print axioms LibAOmega6Q5R56Box.hok15
#print axioms LibAOmega6Q5R56Box.hok17
#print axioms LibAOmega6Q5R56Box.hok19
#print axioms LibAOmega6Q5R56Box.hok21
#print axioms LibAOmega6Q5R56Box.hok23
#print axioms LibAOmega6Q5R56Box.hok25
#print axioms LibAOmega6Q5R56Box.hok27
#print axioms LibAOmega6Q5R56Box.hok29
#print axioms LibAOmega6Q5R56Box.hok31
#print axioms LibAOmega6Q5R56Box.hok33
#print axioms LibAOmega6Q5R56Box.hok35
#print axioms LibAOmega6Q5R56Box.hok37
#print axioms LibAOmega6Q5R56Box.hok39
#print axioms LibAOmega6Q5R56Box.hok41
#print axioms LibAOmega6Q5R56Box.hok43
#print axioms LibAOmega6Q5R56Box.hok45
#print axioms LibAOmega6Q5R56Box.hok47
#print axioms LibAOmega6Q5R56Box.hok49
#print axioms LibAOmega6Q5R56Box.hok52
#print axioms LibAOmega6Q5R56Box.hok54
#print axioms LibAOmega6Q5R56Box.hok56
#print axioms LibAOmega6Q5R56Box.hok58
#print axioms LibAOmega6Q5R56Box.hok60
#print axioms LibAOmega6Q5R56Box.hok62
#print axioms LibAOmega6Q5R56Box.hok64
#print axioms LibAOmega6Q5R56Box.hok66
#print axioms LibAOmega6Q5R56Box.hok68
#print axioms LibAOmega6Q5R56Box.hok70
#print axioms LibAOmega6Q5R56Box.hok72
#print axioms LibAOmega6Q5R56Box.hok74
#print axioms LibAOmega6Q5R56Box.hok76
#print axioms LibAOmega6Q5R56Box.hok78
#print axioms LibAOmega6Q5R56Box.hok80
#print axioms LibAOmega6Q5R56Box.hok82
#print axioms LibAOmega6Q5R56Box.hok84
#print axioms LibAOmega6Q5R56Box.hok86
#print axioms LibAOmega6Q5R56Box.hok88
#print axioms LibAOmega6Q5R56Box.hok90
#print axioms LibAOmega6Q5R56Box.hok92
#print axioms LibAOmega6Q5R56Box.hok96
#print axioms LibAOmega6Q5R56Box.hok97
#print axioms LibAOmega6Q5R56Box.hok98
#print axioms LibAOmega6Q5R56Box.hok100
#print axioms LibAOmega6Q5R56Box.hok106
#print axioms LibAOmega6Q5R56Box.hok108
#print axioms LibAOmega6Q5R56Box.hok110
#print axioms LibAOmega6Q5R56Box.hok111
#print axioms LibAOmega6Q5R56Box.hok112
#print axioms LibAOmega6Q5R56Box.hok113
#print axioms LibAOmega6Q5R56Box.hok114
#print axioms LibAOmega6Q5R56Box.hok115
#print axioms LibAOmega6Q5R56Box.hok117
#print axioms LibAOmega6Q5R56Box.hok119
#print axioms LibAOmega6Q5R56Box.hok121
#print axioms LibAOmega6Q5R56Box.hok123
#print axioms LibAOmega6Q5R56Box.hok125
#print axioms LibAOmega6Q5R56Box.hok127
#print axioms LibAOmega6Q5R56Box.hok129
#print axioms LibAOmega6Q5R56Box.hok131
#print axioms LibAOmega6Q5R56Box.hok133
#print axioms LibAOmega6Q5R56Box.hok135
#print axioms LibAOmega6Q5R56Box.hok137
#print axioms LibAOmega6Q5R56Box.hok139
#print axioms LibAOmega6Q5R56Box.hok141
#print axioms LibAOmega6Q5R56Box.hok143
#print axioms LibAOmega6Q5R56Box.hok145
#print axioms LibAOmega6Q5R56Box.hok147
#print axioms LibAOmega6Q5R56Box.hok149
#print axioms LibAOmega6Q5R56Box.hok151
#print axioms LibAOmega6Q5R56Box.hok153
#print axioms LibAOmega6Q5R56Box.hok155
#print axioms LibAOmega6Q5R56Box.hok157
#print axioms LibAOmega6Q5R56Box.hok159
#print axioms LibAOmega6Q5R56Box.hok161
#print axioms LibAOmega6Q5R56Box.hok163
#print axioms LibAOmega6Q5R56Box.hok167
#print axioms LibAOmega6Q5R56Box.hok168
#print axioms LibAOmega6Q5R56Box.hok169
#print axioms LibAOmega6Q5R56Box.hok171
#print axioms LibAOmega6Q5R56Box.hok177
#print axioms LibAOmega6Q5R56Box.hok179
#print axioms LibAOmega6Q5R56Box.hok181
#print axioms LibAOmega6Q5R56Box.hok182
#print axioms LibAOmega6Q5R56Box.hok183
#print axioms LibAOmega6Q5R56Box.hok184
#print axioms LibAOmega6Q5R56Box.hok185
#print axioms LibAOmega6Q5R56Box.hok186
#print axioms LibAOmega6Q5R56Box.hok187
#print axioms LibAOmega6Q5R56Box.hok95
#print axioms LibAOmega6Q5R56Box.hok94
#print axioms LibAOmega6Q5R56Box.hok109
#print axioms LibAOmega6Q5R56Box.hok107
#print axioms LibAOmega6Q5R56Box.hok105
#print axioms LibAOmega6Q5R56Box.hok104
#print axioms LibAOmega6Q5R56Box.hok103
#print axioms LibAOmega6Q5R56Box.hok102
#print axioms LibAOmega6Q5R56Box.hok101
#print axioms LibAOmega6Q5R56Box.hok99
#print axioms LibAOmega6Q5R56Box.hok93
#print axioms LibAOmega6Q5R56Box.hok91
#print axioms LibAOmega6Q5R56Box.hok89
#print axioms LibAOmega6Q5R56Box.hok87
#print axioms LibAOmega6Q5R56Box.hok85
#print axioms LibAOmega6Q5R56Box.hok83
#print axioms LibAOmega6Q5R56Box.hok81
#print axioms LibAOmega6Q5R56Box.hok79
#print axioms LibAOmega6Q5R56Box.hok77
#print axioms LibAOmega6Q5R56Box.hok75
#print axioms LibAOmega6Q5R56Box.hok73
#print axioms LibAOmega6Q5R56Box.hok71
#print axioms LibAOmega6Q5R56Box.hok69
#print axioms LibAOmega6Q5R56Box.hok67
#print axioms LibAOmega6Q5R56Box.hok65
#print axioms LibAOmega6Q5R56Box.hok63
#print axioms LibAOmega6Q5R56Box.hok61
#print axioms LibAOmega6Q5R56Box.hok59
#print axioms LibAOmega6Q5R56Box.hok57
#print axioms LibAOmega6Q5R56Box.hok55
#print axioms LibAOmega6Q5R56Box.hok53
#print axioms LibAOmega6Q5R56Box.hok51
#print axioms LibAOmega6Q5R56Box.hok166
#print axioms LibAOmega6Q5R56Box.hok165
#print axioms LibAOmega6Q5R56Box.hok180
#print axioms LibAOmega6Q5R56Box.hok178
#print axioms LibAOmega6Q5R56Box.hok176
#print axioms LibAOmega6Q5R56Box.hok175
#print axioms LibAOmega6Q5R56Box.hok174
#print axioms LibAOmega6Q5R56Box.hok173
#print axioms LibAOmega6Q5R56Box.hok172
#print axioms LibAOmega6Q5R56Box.hok170
#print axioms LibAOmega6Q5R56Box.hok164
#print axioms LibAOmega6Q5R56Box.hok162
#print axioms LibAOmega6Q5R56Box.hok160
#print axioms LibAOmega6Q5R56Box.hok158
#print axioms LibAOmega6Q5R56Box.hok156
#print axioms LibAOmega6Q5R56Box.hok154
#print axioms LibAOmega6Q5R56Box.hok152
#print axioms LibAOmega6Q5R56Box.hok150
#print axioms LibAOmega6Q5R56Box.hok148
#print axioms LibAOmega6Q5R56Box.hok146
#print axioms LibAOmega6Q5R56Box.hok144
#print axioms LibAOmega6Q5R56Box.hok142
#print axioms LibAOmega6Q5R56Box.hok140
#print axioms LibAOmega6Q5R56Box.hok138
#print axioms LibAOmega6Q5R56Box.hok136
#print axioms LibAOmega6Q5R56Box.hok134
#print axioms LibAOmega6Q5R56Box.hok132
#print axioms LibAOmega6Q5R56Box.hok130
#print axioms LibAOmega6Q5R56Box.hok128
#print axioms LibAOmega6Q5R56Box.hok126
#print axioms LibAOmega6Q5R56Box.hok124
#print axioms LibAOmega6Q5R56Box.hok122
#print axioms LibAOmega6Q5R56Box.hok120
#print axioms LibAOmega6Q5R56Box.hok118
#print axioms LibAOmega6Q5R56Box.hok116
#print axioms LibAOmega6Q5R56Box.hok50
#print axioms LibAOmega6Q5R56Box.hok48
#print axioms LibAOmega6Q5R56Box.hok46
#print axioms LibAOmega6Q5R56Box.hok44
#print axioms LibAOmega6Q5R56Box.hok42
#print axioms LibAOmega6Q5R56Box.hok40
#print axioms LibAOmega6Q5R56Box.hok38
#print axioms LibAOmega6Q5R56Box.hok36
#print axioms LibAOmega6Q5R56Box.hok34
#print axioms LibAOmega6Q5R56Box.hok32
#print axioms LibAOmega6Q5R56Box.hok30
#print axioms LibAOmega6Q5R56Box.hok28
#print axioms LibAOmega6Q5R56Box.hok26
#print axioms LibAOmega6Q5R56Box.hok24
#print axioms LibAOmega6Q5R56Box.hok22
#print axioms LibAOmega6Q5R56Box.hok20
#print axioms LibAOmega6Q5R56Box.hok18
#print axioms LibAOmega6Q5R56Box.hok16
#print axioms LibAOmega6Q5R56Box.hok14
#print axioms LibAOmega6Q5R56Box.hok12
#print axioms LibAOmega6Q5R56Box.hok10
#print axioms LibAOmega6Q5R56Box.hok8
#print axioms LibAOmega6Q5R56Box.hok6
#print axioms LibAOmega6Q5R56Box.hok4
#print axioms LibAOmega6Q5R56Box.hok3
#print axioms LibAOmega6Q5R56Box.hok2
#print axioms LibAOmega6Q5R56Box.hok0
