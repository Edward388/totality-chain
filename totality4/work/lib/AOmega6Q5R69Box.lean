/-
  lib/AOmega6Q5R69Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R69 above the chunks (91 inner nodes, 0 holes, 91 chunks in 9 modules, 146825 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R69C00
import lib.AOmega6Q5R69C01
import lib.AOmega6Q5R69C02
import lib.AOmega6Q5R69C03
import lib.AOmega6Q5R69C04
import lib.AOmega6Q5R69C05
import lib.AOmega6Q5R69C06
import lib.AOmega6Q5R69C07
import lib.AOmega6Q5R69C08

set_option maxRecDepth 100000

namespace LibAOmega6Q5R69Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R69C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨54, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R69C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R69C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨54, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R69C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R69C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨54, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R69C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R69C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨54, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R69C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R69C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨54, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R69C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R69C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨54, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R69C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R69C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨54, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R69C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R69C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨54, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R69C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R69C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨54, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R69C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R69C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨54, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R69C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R69C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨54, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R69C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R69C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨54, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R69C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R69C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨54, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R69C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R69C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨54, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R69C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R69C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨54, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R69C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R69C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨54, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R69C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R69C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨54, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R69C00.ok33

def hc37 : HCert := HCert.base LibAOmega6Q5R69C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, (some 99), 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R69C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R69C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R69C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R69C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R69C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R69C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R69C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R69C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R69C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R69C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 1, (some 1)⟩, ⟨100, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R69C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R69C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R69C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R69C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R69C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R69C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R69C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R69C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R69C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R69C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, (some 2)⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R69C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R69C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, (some 3)⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R69C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R69C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 2, (some 2)⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R69C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R69C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 3, (some 3)⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R69C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R69C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 2, (some 2)⟩, ⟨100, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R69C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R69C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 3, (some 3)⟩, ⟨100, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R69C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R69C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R69C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R69C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R69C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R69C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R69C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R69C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, (some 4)⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R69C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R69C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 4, (some 4)⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R69C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R69C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 4, (some 4)⟩, ⟨100, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R69C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R69C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R69C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R69C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, (some 5)⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R69C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R69C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 5, (some 5)⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R69C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R69C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 5, (some 5)⟩, ⟨100, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R69C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R69C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R69C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R69C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R69C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R69C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R69C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R69C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R69C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R69C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, (some 6)⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R69C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R69C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, (some 7)⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R69C00.ok99

def hc102 : HCert := HCert.base LibAOmega6Q5R69C00.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 6, (some 6)⟩, ⟨100, none, 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R69C00.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R69C00.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 7, (some 7)⟩, ⟨100, none, 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R69C00.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R69C00.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨100, (some 201), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R69C00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R69C00.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨202, (some 209), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R69C00.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R69C00.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨210, (some 421), 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R69C00.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R69C00.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨422, (some 429), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R69C00.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R69C00.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨430, (some 861), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R69C00.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R69C00.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨862, (some 1725), 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R69C00.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R69C00.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, (some 1731), 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R69C00.ok118

def hc120 : HCert := HCert.base LibAOmega6Q5R69C00.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, (some 3465), 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R69C00.ok120

def hc122 : HCert := HCert.base LibAOmega6Q5R69C00.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, (some 6933), 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R69C00.ok122

def hc124 : HCert := HCert.base LibAOmega6Q5R69C00.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, (some 6945), 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R69C00.ok124

def hc126 : HCert := HCert.base LibAOmega6Q5R69C00.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R69C00.ok126

def hc128 : HCert := HCert.base LibAOmega6Q5R69C00.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, (some 13899), 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R69C00.ok128

def hc132 : HCert := HCert.base LibAOmega6Q5R69C01.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 20849), 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R69C01.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R69C01.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 20855), 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R69C01.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R69C02.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 24327), 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R69C02.ok136

def hc137 : HCert := HCert.base LibAOmega6Q5R69C03.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨24328, (some 27798), 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R69C03.ok137

def hc138 : HCert := HCert.base LibAOmega6Q5R69C03.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨27799, (some 27801), 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R69C03.ok138

def hc139 : HCert := HCert.base LibAOmega6Q5R69C03.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨27802, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R69C03.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R69C03.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 7, (some 7)⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R69C03.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R69C03.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 6, (some 6)⟩, ⟨100, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R69C03.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R69C03.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 7, (some 7)⟩, ⟨100, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R69C03.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R69C03.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨100, (some 201), 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R69C03.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R69C03.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨202, (some 209), 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R69C03.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R69C03.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨210, (some 421), 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R69C03.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R69C03.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨422, (some 429), 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R69C03.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R69C03.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨430, (some 861), 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R69C03.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R69C03.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨862, (some 1725), 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R69C03.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R69C03.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, (some 1731), 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R69C03.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R69C03.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, (some 3465), 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R69C03.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R69C03.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, (some 6933), 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R69C03.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R69C03.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, (some 6945), 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R69C03.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R69C04.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R69C04.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R69C04.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, (some 13899), 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R69C04.ok169

def hc173 : HCert := HCert.base LibAOmega6Q5R69C05.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 20849), 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R69C05.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R69C05.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 20855), 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R69C05.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R69C06.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 24327), 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R69C06.ok177

def hc178 : HCert := HCert.base LibAOmega6Q5R69C07.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨24328, (some 27798), 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R69C07.ok178

def hc179 : HCert := HCert.base LibAOmega6Q5R69C07.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨27799, (some 27801), 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R69C07.ok179

def hc180 : HCert := HCert.base LibAOmega6Q5R69C07.c180
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨27802, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q5R69C07.ok180

def hc181 : HCert := HCert.base LibAOmega6Q5R69C08.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨97, none, 1, none⟩, ⟨54, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R69C08.ok181

def hc135 : HCert := HCert.splitP 5 24327 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 27798), 1, none⟩] hc135 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 27798), 1, none⟩] 5 24327 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitP 5 20855 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 27798), 1, none⟩] hc133 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 27798), 1, none⟩] 5 20855 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitP 5 20849 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27798), 1, none⟩] hc131 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27798), 1, none⟩] 5 20849 hc132 hc133 (by decide) hok132 hok133

def hc130 : HCert := HCert.splitP 5 27798 hc131 hc138
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27801), 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27801), 1, none⟩] 5 27798 hc131 hc138 (by decide) hok131 hok138

def hc129 : HCert := HCert.splitP 5 27801 hc130 hc139
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, none, 1, none⟩] hc129 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, none, 1, none⟩] 5 27801 hc130 hc139 (by decide) hok130 hok139

def hc127 : HCert := HCert.splitP 5 13899 hc128 hc129
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, none, 1, none⟩] hc127 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, none, 1, none⟩] 5 13899 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitP 5 13893 hc126 hc127
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] hc125 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] 5 13893 hc126 hc127 (by decide) hok126 hok127

def hc123 : HCert := HCert.splitP 5 6945 hc124 hc125
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] hc123 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] 5 6945 hc124 hc125 (by decide) hok124 hok125

def hc121 : HCert := HCert.splitP 5 6933 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] 5 6933 hc122 hc123 (by decide) hok122 hok123

def hc119 : HCert := HCert.splitP 5 3465 hc120 hc121
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] 5 3465 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitP 5 1731 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] 5 1731 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 5 1725 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] 5 1725 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 5 861 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] 5 861 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 5 429 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] 5 429 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 5 421 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] 5 421 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 5 209 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] 5 209 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 201 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] 5 201 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitE 4 7 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] hc103 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] 4 7 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitE 4 6 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc101 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, (some 6)⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 4 6 hc102 hc103 (by decide) hok102 hok103

def hc176 : HCert := HCert.splitP 5 24327 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 27798), 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20856, (some 27798), 1, none⟩] 5 24327 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitP 5 20855 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 27798), 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨20850, (some 27798), 1, none⟩] 5 20855 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitP 5 20849 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27798), 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27798), 1, none⟩] 5 20849 hc173 hc174 (by decide) hok173 hok174

def hc171 : HCert := HCert.splitP 5 27798 hc172 hc179
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27801), 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, (some 27801), 1, none⟩] 5 27798 hc172 hc179 (by decide) hok172 hok179

def hc170 : HCert := HCert.splitP 5 27801 hc171 hc180
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13900, none, 1, none⟩] 5 27801 hc171 hc180 (by decide) hok171 hok180

def hc168 : HCert := HCert.splitP 5 13899 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨13894, none, 1, none⟩] 5 13899 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 5 13893 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] 5 13893 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitP 5 6945 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] 5 6945 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitP 5 6933 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] 5 6933 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 5 3465 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] 5 3465 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 5 1731 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] 5 1731 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 5 1725 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] 5 1725 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 5 861 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] 5 861 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 5 429 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] 5 429 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 5 421 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] 5 421 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 5 209 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] 5 209 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 5 201 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] 5 201 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitE 4 7 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] hc144 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] 4 7 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitE 4 6 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc142 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 8, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 4 6 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitE 3 7 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 7, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc140 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 7, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 3 7 hc141 hc142 (by decide) hok141 hok142

def hc100 : HCert := HCert.splitE 3 6 hc101 hc140
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc100 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 3 6 hc101 hc140 (by decide) hok101 hok140

def hc98 : HCert := HCert.splitE 2 7 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc98 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 2 7 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitE 2 6 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc96 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 2 6 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitE 1 7 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc94 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 1 7 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitE 1 6 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc92 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 1 6 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitE 0 7 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc90 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 0 7 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitE 0 6 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] hc88 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 0 6 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitE 4 5 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc86 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 6, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] 4 5 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitE 3 5 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc84 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] 3 5 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitE 2 5 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc82 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] 2 5 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitE 1 5 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] hc80 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] 1 5 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitE 4 4 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc78 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 5, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 4 4 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitE 3 4 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc76 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 3 4 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitE 2 4 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc74 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 2 4 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitE 1 4 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc72 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 1 4 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitE 0 5 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc70 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 0 5 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitE 0 4 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] hc68 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 0 4 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 4 3 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 3, none⟩, ⟨100, none, 1, none⟩] hc66 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 3, none⟩, ⟨100, none, 1, none⟩] 4 3 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 4 2 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc64 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 4, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 4 2 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 3 3 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 3, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc62 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 3, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 3 3 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitE 3 2 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc60 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 3 2 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitE 2 3 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc58 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 2 3 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitE 2 2 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc56 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 2 2 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitE 1 3 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc54 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 1 3 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitE 1 2 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc52 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 1 2 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitE 0 3 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc50 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 0 3 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitE 0 2 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] hc48 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 0 2 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitE 4 1 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc46 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 4 1 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitE 3 1 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc44 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 3 1 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitE 2 1 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc42 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 2 1 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitE 1 1 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc40 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 1 1 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitE 0 1 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] hc38 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 0 1 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 5 99 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩] 5 99 hc37 hc38 (by decide) hok37 hok38

def hc35 : HCert := HCert.tight 4 hc36
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨54, none, 1, none⟩] hc35 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨54, none, 1, none⟩] 4 hc36 (by decide) hok36

def hc34 : HCert := HCert.splitP 4 96 hc35 hc181
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, none, 1, none⟩, ⟨54, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 96 hc35 hc181 (by decide) hok35 hok181

def hc32 : HCert := HCert.splitP 4 95 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, none, 1, none⟩, ⟨54, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 95 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 88 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, none, 1, none⟩, ⟨54, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 88 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 87 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, none, 1, none⟩, ⟨54, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 87 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 82 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, none, 1, none⟩, ⟨54, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 82 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 81 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, none, 1, none⟩, ⟨54, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 81 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 78 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 78 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 77 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 77 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 72 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 72 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 71 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 71 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 70 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 70 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 69 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 69 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 66 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 66 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 65 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 65 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 60 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 60 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 59 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 59 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 58 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 58 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 57 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 57 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R69Box

#print axioms LibAOmega6Q5R69Box.cert_ok

#print axioms LibAOmega6Q5R69Box.hok1
#print axioms LibAOmega6Q5R69Box.hok3
#print axioms LibAOmega6Q5R69Box.hok5
#print axioms LibAOmega6Q5R69Box.hok7
#print axioms LibAOmega6Q5R69Box.hok9
#print axioms LibAOmega6Q5R69Box.hok11
#print axioms LibAOmega6Q5R69Box.hok13
#print axioms LibAOmega6Q5R69Box.hok15
#print axioms LibAOmega6Q5R69Box.hok17
#print axioms LibAOmega6Q5R69Box.hok19
#print axioms LibAOmega6Q5R69Box.hok21
#print axioms LibAOmega6Q5R69Box.hok23
#print axioms LibAOmega6Q5R69Box.hok25
#print axioms LibAOmega6Q5R69Box.hok27
#print axioms LibAOmega6Q5R69Box.hok29
#print axioms LibAOmega6Q5R69Box.hok31
#print axioms LibAOmega6Q5R69Box.hok33
#print axioms LibAOmega6Q5R69Box.hok37
#print axioms LibAOmega6Q5R69Box.hok39
#print axioms LibAOmega6Q5R69Box.hok41
#print axioms LibAOmega6Q5R69Box.hok43
#print axioms LibAOmega6Q5R69Box.hok45
#print axioms LibAOmega6Q5R69Box.hok47
#print axioms LibAOmega6Q5R69Box.hok49
#print axioms LibAOmega6Q5R69Box.hok51
#print axioms LibAOmega6Q5R69Box.hok53
#print axioms LibAOmega6Q5R69Box.hok55
#print axioms LibAOmega6Q5R69Box.hok57
#print axioms LibAOmega6Q5R69Box.hok59
#print axioms LibAOmega6Q5R69Box.hok61
#print axioms LibAOmega6Q5R69Box.hok63
#print axioms LibAOmega6Q5R69Box.hok65
#print axioms LibAOmega6Q5R69Box.hok67
#print axioms LibAOmega6Q5R69Box.hok69
#print axioms LibAOmega6Q5R69Box.hok71
#print axioms LibAOmega6Q5R69Box.hok73
#print axioms LibAOmega6Q5R69Box.hok75
#print axioms LibAOmega6Q5R69Box.hok77
#print axioms LibAOmega6Q5R69Box.hok79
#print axioms LibAOmega6Q5R69Box.hok81
#print axioms LibAOmega6Q5R69Box.hok83
#print axioms LibAOmega6Q5R69Box.hok85
#print axioms LibAOmega6Q5R69Box.hok87
#print axioms LibAOmega6Q5R69Box.hok89
#print axioms LibAOmega6Q5R69Box.hok91
#print axioms LibAOmega6Q5R69Box.hok93
#print axioms LibAOmega6Q5R69Box.hok95
#print axioms LibAOmega6Q5R69Box.hok97
#print axioms LibAOmega6Q5R69Box.hok99
#print axioms LibAOmega6Q5R69Box.hok102
#print axioms LibAOmega6Q5R69Box.hok104
#print axioms LibAOmega6Q5R69Box.hok106
#print axioms LibAOmega6Q5R69Box.hok108
#print axioms LibAOmega6Q5R69Box.hok110
#print axioms LibAOmega6Q5R69Box.hok112
#print axioms LibAOmega6Q5R69Box.hok114
#print axioms LibAOmega6Q5R69Box.hok116
#print axioms LibAOmega6Q5R69Box.hok118
#print axioms LibAOmega6Q5R69Box.hok120
#print axioms LibAOmega6Q5R69Box.hok122
#print axioms LibAOmega6Q5R69Box.hok124
#print axioms LibAOmega6Q5R69Box.hok126
#print axioms LibAOmega6Q5R69Box.hok128
#print axioms LibAOmega6Q5R69Box.hok132
#print axioms LibAOmega6Q5R69Box.hok134
#print axioms LibAOmega6Q5R69Box.hok136
#print axioms LibAOmega6Q5R69Box.hok137
#print axioms LibAOmega6Q5R69Box.hok138
#print axioms LibAOmega6Q5R69Box.hok139
#print axioms LibAOmega6Q5R69Box.hok141
#print axioms LibAOmega6Q5R69Box.hok143
#print axioms LibAOmega6Q5R69Box.hok145
#print axioms LibAOmega6Q5R69Box.hok147
#print axioms LibAOmega6Q5R69Box.hok149
#print axioms LibAOmega6Q5R69Box.hok151
#print axioms LibAOmega6Q5R69Box.hok153
#print axioms LibAOmega6Q5R69Box.hok155
#print axioms LibAOmega6Q5R69Box.hok157
#print axioms LibAOmega6Q5R69Box.hok159
#print axioms LibAOmega6Q5R69Box.hok161
#print axioms LibAOmega6Q5R69Box.hok163
#print axioms LibAOmega6Q5R69Box.hok165
#print axioms LibAOmega6Q5R69Box.hok167
#print axioms LibAOmega6Q5R69Box.hok169
#print axioms LibAOmega6Q5R69Box.hok173
#print axioms LibAOmega6Q5R69Box.hok175
#print axioms LibAOmega6Q5R69Box.hok177
#print axioms LibAOmega6Q5R69Box.hok178
#print axioms LibAOmega6Q5R69Box.hok179
#print axioms LibAOmega6Q5R69Box.hok180
#print axioms LibAOmega6Q5R69Box.hok181
#print axioms LibAOmega6Q5R69Box.hok135
#print axioms LibAOmega6Q5R69Box.hok133
#print axioms LibAOmega6Q5R69Box.hok131
#print axioms LibAOmega6Q5R69Box.hok130
#print axioms LibAOmega6Q5R69Box.hok129
#print axioms LibAOmega6Q5R69Box.hok127
#print axioms LibAOmega6Q5R69Box.hok125
#print axioms LibAOmega6Q5R69Box.hok123
#print axioms LibAOmega6Q5R69Box.hok121
#print axioms LibAOmega6Q5R69Box.hok119
#print axioms LibAOmega6Q5R69Box.hok117
#print axioms LibAOmega6Q5R69Box.hok115
#print axioms LibAOmega6Q5R69Box.hok113
#print axioms LibAOmega6Q5R69Box.hok111
#print axioms LibAOmega6Q5R69Box.hok109
#print axioms LibAOmega6Q5R69Box.hok107
#print axioms LibAOmega6Q5R69Box.hok105
#print axioms LibAOmega6Q5R69Box.hok103
#print axioms LibAOmega6Q5R69Box.hok101
#print axioms LibAOmega6Q5R69Box.hok176
#print axioms LibAOmega6Q5R69Box.hok174
#print axioms LibAOmega6Q5R69Box.hok172
#print axioms LibAOmega6Q5R69Box.hok171
#print axioms LibAOmega6Q5R69Box.hok170
#print axioms LibAOmega6Q5R69Box.hok168
#print axioms LibAOmega6Q5R69Box.hok166
#print axioms LibAOmega6Q5R69Box.hok164
#print axioms LibAOmega6Q5R69Box.hok162
#print axioms LibAOmega6Q5R69Box.hok160
#print axioms LibAOmega6Q5R69Box.hok158
#print axioms LibAOmega6Q5R69Box.hok156
#print axioms LibAOmega6Q5R69Box.hok154
#print axioms LibAOmega6Q5R69Box.hok152
#print axioms LibAOmega6Q5R69Box.hok150
#print axioms LibAOmega6Q5R69Box.hok148
#print axioms LibAOmega6Q5R69Box.hok146
#print axioms LibAOmega6Q5R69Box.hok144
#print axioms LibAOmega6Q5R69Box.hok142
#print axioms LibAOmega6Q5R69Box.hok140
#print axioms LibAOmega6Q5R69Box.hok100
#print axioms LibAOmega6Q5R69Box.hok98
#print axioms LibAOmega6Q5R69Box.hok96
#print axioms LibAOmega6Q5R69Box.hok94
#print axioms LibAOmega6Q5R69Box.hok92
#print axioms LibAOmega6Q5R69Box.hok90
#print axioms LibAOmega6Q5R69Box.hok88
#print axioms LibAOmega6Q5R69Box.hok86
#print axioms LibAOmega6Q5R69Box.hok84
#print axioms LibAOmega6Q5R69Box.hok82
#print axioms LibAOmega6Q5R69Box.hok80
#print axioms LibAOmega6Q5R69Box.hok78
#print axioms LibAOmega6Q5R69Box.hok76
#print axioms LibAOmega6Q5R69Box.hok74
#print axioms LibAOmega6Q5R69Box.hok72
#print axioms LibAOmega6Q5R69Box.hok70
#print axioms LibAOmega6Q5R69Box.hok68
#print axioms LibAOmega6Q5R69Box.hok66
#print axioms LibAOmega6Q5R69Box.hok64
#print axioms LibAOmega6Q5R69Box.hok62
#print axioms LibAOmega6Q5R69Box.hok60
#print axioms LibAOmega6Q5R69Box.hok58
#print axioms LibAOmega6Q5R69Box.hok56
#print axioms LibAOmega6Q5R69Box.hok54
#print axioms LibAOmega6Q5R69Box.hok52
#print axioms LibAOmega6Q5R69Box.hok50
#print axioms LibAOmega6Q5R69Box.hok48
#print axioms LibAOmega6Q5R69Box.hok46
#print axioms LibAOmega6Q5R69Box.hok44
#print axioms LibAOmega6Q5R69Box.hok42
#print axioms LibAOmega6Q5R69Box.hok40
#print axioms LibAOmega6Q5R69Box.hok38
#print axioms LibAOmega6Q5R69Box.hok36
#print axioms LibAOmega6Q5R69Box.hok35
#print axioms LibAOmega6Q5R69Box.hok34
#print axioms LibAOmega6Q5R69Box.hok32
#print axioms LibAOmega6Q5R69Box.hok30
#print axioms LibAOmega6Q5R69Box.hok28
#print axioms LibAOmega6Q5R69Box.hok26
#print axioms LibAOmega6Q5R69Box.hok24
#print axioms LibAOmega6Q5R69Box.hok22
#print axioms LibAOmega6Q5R69Box.hok20
#print axioms LibAOmega6Q5R69Box.hok18
#print axioms LibAOmega6Q5R69Box.hok16
#print axioms LibAOmega6Q5R69Box.hok14
#print axioms LibAOmega6Q5R69Box.hok12
#print axioms LibAOmega6Q5R69Box.hok10
#print axioms LibAOmega6Q5R69Box.hok8
#print axioms LibAOmega6Q5R69Box.hok6
#print axioms LibAOmega6Q5R69Box.hok4
#print axioms LibAOmega6Q5R69Box.hok2
#print axioms LibAOmega6Q5R69Box.hok0
