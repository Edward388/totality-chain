/-
  lib/AOmega6Q5R25Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R25 above the chunks (428 inner nodes, 1 holes, 425 chunks in 12 modules, 223863 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R25C00
import lib.AOmega6Q5R25C01
import lib.AOmega6Q5R25C02
import lib.AOmega6Q5R25C03
import lib.AOmega6Q5R25C04
import lib.AOmega6Q5R25C05
import lib.AOmega6Q5R25C06
import lib.AOmega6Q5R25C07
import lib.AOmega6Q5R25C08
import lib.AOmega6Q5R25C09
import lib.AOmega6Q5R25C10
import lib.AOmega6Q5R25C11

set_option maxRecDepth 100000

namespace LibAOmega6Q5R25Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R25C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨24, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R25C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R25C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨24, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R25C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R25C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨24, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R25C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R25C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨24, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R25C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R25C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨24, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R25C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R25C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨24, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R25C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R25C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨24, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R25C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R25C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨24, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R25C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R25C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨24, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R25C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R25C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨24, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R25C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R25C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨24, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R25C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R25C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨24, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R25C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R25C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨24, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R25C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R25C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨24, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R25C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R25C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨24, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R25C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R25C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨24, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R25C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R25C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨24, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R25C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R25C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨24, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R25C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R25C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨24, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R25C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R25C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨24, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R25C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R25C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨24, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R25C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R25C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨24, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R25C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R25C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨24, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R25C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R25C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨24, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R25C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R25C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨24, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R25C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R25C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨24, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R25C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R25C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨24, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R25C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R25C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨24, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R25C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R25C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨24, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R25C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R25C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨24, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R25C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R25C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨24, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R25C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R25C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨24, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R25C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R25C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨24, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R25C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R25C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨24, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R25C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R25C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨24, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R25C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R25C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨24, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R25C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R25C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨24, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R25C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R25C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨24, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R25C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R25C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨24, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R25C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R25C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨24, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R25C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R25C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨24, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R25C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R25C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨24, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R25C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R25C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨24, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R25C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R25C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨24, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R25C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R25C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨24, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R25C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R25C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨24, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R25C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R25C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨24, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R25C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R25C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨24, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R25C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R25C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨24, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R25C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R25C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨24, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R25C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R25C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨24, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R25C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R25C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨24, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R25C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R25C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨24, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R25C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R25C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨24, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R25C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R25C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨24, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R25C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R25C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨24, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R25C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R25C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨24, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R25C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R25C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨24, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R25C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R25C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨24, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R25C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R25C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨24, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R25C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R25C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨24, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R25C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R25C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨24, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R25C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R25C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨24, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R25C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R25C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨24, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R25C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R25C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨24, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R25C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R25C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨24, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R25C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R25C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨24, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R25C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R25C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨24, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R25C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R25C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨24, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R25C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R25C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨24, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R25C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R25C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨24, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R25C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R25C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨24, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R25C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R25C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨24, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R25C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R25C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨24, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R25C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R25C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨24, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R25C00.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R25C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨24, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R25C00.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R25C00.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨24, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R25C00.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R25C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨24, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R25C00.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R25C00.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨24, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R25C00.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R25C00.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨24, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R25C00.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R25C00.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨24, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R25C00.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R25C00.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨24, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R25C00.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R25C00.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨24, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R25C00.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R25C00.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨24, none, 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R25C00.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R25C00.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨24, none, 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R25C00.ok169

def hc171 : HCert := HCert.base LibAOmega6Q5R25C00.c171
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨24, none, 1, none⟩] hc171 = true := base_okH LibAOmega6Q5R25C00.ok171

def hc173 : HCert := HCert.base LibAOmega6Q5R25C00.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨24, none, 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R25C00.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R25C00.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨24, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R25C00.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R25C00.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨24, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R25C00.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R25C00.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨24, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R25C00.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R25C00.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨24, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R25C00.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R25C00.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨24, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R25C00.ok183

def hc185 : HCert := HCert.base LibAOmega6Q5R25C00.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨24, none, 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R25C00.ok185

def hc187 : HCert := HCert.base LibAOmega6Q5R25C00.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨24, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R25C00.ok187

def hc189 : HCert := HCert.base LibAOmega6Q5R25C00.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨24, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R25C00.ok189

def hc193 : HCert := HCert.base LibAOmega6Q5R25C00.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, (some 269), 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R25C00.ok193

def hc195 : HCert := HCert.base LibAOmega6Q5R25C00.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R25C00.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R25C00.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R25C00.ok197

def hc202 : HCert := HCert.base LibAOmega6Q5R25C00.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R25C00.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R25C00.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R25C00.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R25C00.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R25C00.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R25C00.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R25C00.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R25C00.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R25C00.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R25C00.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R25C00.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R25C00.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R25C00.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R25C00.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R25C00.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R25C00.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R25C00.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R25C00.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R25C00.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R25C00.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R25C00.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R25C00.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R25C00.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R25C00.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, (some 541), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R25C00.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R25C00.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, (some 545), 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R25C00.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R25C00.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, (some 1093), 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R25C00.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R25C00.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, (some 1095), 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R25C00.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R25C00.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, (some 2193), 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R25C00.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R25C00.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, (some 2201), 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R25C00.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R25C00.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, (some 4405), 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R25C00.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R25C00.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4406, (some 4407), 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R25C00.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R25C00.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4408, (some 8817), 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R25C00.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5R25C00.c244
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨8818, (some 17637), 1, none⟩] hc244 = true := base_okH LibAOmega6Q5R25C00.ok244

def hc245 : HCert := HCert.base LibAOmega6Q5R25C01.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨17638, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R25C01.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R25C01.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R25C01.ok247

def hc249 : HCert := HCert.base LibAOmega6Q5R25C01.c249
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc249 = true := base_okH LibAOmega6Q5R25C01.ok249

def hc251 : HCert := HCert.base LibAOmega6Q5R25C01.c251
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc251 = true := base_okH LibAOmega6Q5R25C01.ok251

def hc253 : HCert := HCert.base LibAOmega6Q5R25C01.c253
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc253 = true := base_okH LibAOmega6Q5R25C01.ok253

def hc255 : HCert := HCert.base LibAOmega6Q5R25C01.c255
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 2, (some 2)⟩, ⟨270, none, 1, none⟩] hc255 = true := base_okH LibAOmega6Q5R25C01.ok255

def hc257 : HCert := HCert.base LibAOmega6Q5R25C01.c257
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 3, (some 3)⟩, ⟨270, none, 1, none⟩] hc257 = true := base_okH LibAOmega6Q5R25C01.ok257

def hc259 : HCert := HCert.base LibAOmega6Q5R25C01.c259
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q5R25C01.ok259

def hc261 : HCert := HCert.base LibAOmega6Q5R25C01.c261
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc261 = true := base_okH LibAOmega6Q5R25C01.ok261

def hc263 : HCert := HCert.base LibAOmega6Q5R25C01.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R25C01.ok263

def hc265 : HCert := HCert.base LibAOmega6Q5R25C01.c265
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc265 = true := base_okH LibAOmega6Q5R25C01.ok265

def hc267 : HCert := HCert.base LibAOmega6Q5R25C01.c267
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 4, (some 4)⟩, ⟨270, none, 1, none⟩] hc267 = true := base_okH LibAOmega6Q5R25C01.ok267

def hc269 : HCert := HCert.base LibAOmega6Q5R25C01.c269
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 5, (some 5)⟩, ⟨270, none, 1, none⟩] hc269 = true := base_okH LibAOmega6Q5R25C01.ok269

def hc271 : HCert := HCert.base LibAOmega6Q5R25C01.c271
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc271 = true := base_okH LibAOmega6Q5R25C01.ok271

def hc273 : HCert := HCert.base LibAOmega6Q5R25C01.c273
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc273 = true := base_okH LibAOmega6Q5R25C01.ok273

def hc275 : HCert := HCert.base LibAOmega6Q5R25C01.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R25C01.ok275

def hc277 : HCert := HCert.base LibAOmega6Q5R25C01.c277
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc277 = true := base_okH LibAOmega6Q5R25C01.ok277

def hc279 : HCert := HCert.base LibAOmega6Q5R25C01.c279
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 6, (some 6)⟩, ⟨270, none, 1, none⟩] hc279 = true := base_okH LibAOmega6Q5R25C01.ok279

def hc281 : HCert := HCert.base LibAOmega6Q5R25C01.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 7, (some 7)⟩, ⟨270, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R25C01.ok281

def hc283 : HCert := HCert.base LibAOmega6Q5R25C01.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨270, (some 541), 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R25C01.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R25C01.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨542, (some 545), 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R25C01.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R25C01.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨546, (some 1093), 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R25C01.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R25C01.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, (some 1095), 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R25C01.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R25C01.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, (some 2193), 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R25C01.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R25C01.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, (some 2201), 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R25C01.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R25C01.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, (some 4405), 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R25C01.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R25C01.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4406, (some 4407), 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R25C01.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R25C01.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 8817), 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R25C01.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R25C02.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨8818, (some 17637), 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R25C02.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R25C02.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17638, (some 17655), 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R25C02.ok303

def hc307 : HCert := HCert.base LibAOmega6Q5R25C03.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, (some 26483), 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R25C03.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R25C03.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26484, (some 26487), 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R25C03.ok309

def hc311 : HCert := HCert.base LibAOmega6Q5R25C04.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26488, (some 30899), 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R25C04.ok311

def hc312 : HCert := HCert.base LibAOmega6Q5R25C05.c312
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨30900, (some 35310), 1, none⟩] hc312 = true := base_okH LibAOmega6Q5R25C05.ok312

def hc313 : HCert := HCert.base LibAOmega6Q5R25C05.c313
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨35311, (some 35313), 1, none⟩] hc313 = true := base_okH LibAOmega6Q5R25C05.ok313

def hc314 : HCert := HCert.base LibAOmega6Q5R25C06.c314
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨35314, none, 1, none⟩] hc314 = true := base_okH LibAOmega6Q5R25C06.ok314

def hc315 : HCert := HCert.base LibAOmega6Q5R25C06.c315
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc315 = true := base_okH LibAOmega6Q5R25C06.ok315

def hc316 : HCert := HCert.base LibAOmega6Q5R25C06.c316
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc316 = true := base_okH LibAOmega6Q5R25C06.ok316

def hc318 : HCert := HCert.base LibAOmega6Q5R25C06.c318
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨24, none, 1, none⟩] hc318 = true := base_okH LibAOmega6Q5R25C06.ok318

def hc322 : HCert := HCert.base LibAOmega6Q5R25C06.c322
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨271, (some 275), 1, none⟩] hc322 = true := base_okH LibAOmega6Q5R25C06.ok322

def hc324 : HCert := HCert.base LibAOmega6Q5R25C06.c324
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] hc324 = true := base_okH LibAOmega6Q5R25C06.ok324

def hc326 : HCert := HCert.base LibAOmega6Q5R25C06.c326
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] hc326 = true := base_okH LibAOmega6Q5R25C06.ok326

def hc328 : HCert := HCert.base LibAOmega6Q5R25C06.c328
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 1, (some 1)⟩, ⟨276, none, 1, none⟩] hc328 = true := base_okH LibAOmega6Q5R25C06.ok328

def hc332 : HCert := HCert.base LibAOmega6Q5R25C06.c332
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc332 = true := base_okH LibAOmega6Q5R25C06.ok332

def hc334 : HCert := HCert.base LibAOmega6Q5R25C06.c334
theorem hok334 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc334 = true := base_okH LibAOmega6Q5R25C06.ok334

def hc336 : HCert := HCert.base LibAOmega6Q5R25C06.c336
theorem hok336 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc336 = true := base_okH LibAOmega6Q5R25C06.ok336

def hc338 : HCert := HCert.base LibAOmega6Q5R25C06.c338
theorem hok338 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc338 = true := base_okH LibAOmega6Q5R25C06.ok338

def hc340 : HCert := HCert.base LibAOmega6Q5R25C06.c340
theorem hok340 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 2, (some 2)⟩, ⟨276, none, 1, none⟩] hc340 = true := base_okH LibAOmega6Q5R25C06.ok340

def hc342 : HCert := HCert.base LibAOmega6Q5R25C06.c342
theorem hok342 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 3, (some 3)⟩, ⟨276, none, 1, none⟩] hc342 = true := base_okH LibAOmega6Q5R25C06.ok342

def hc344 : HCert := HCert.base LibAOmega6Q5R25C06.c344
theorem hok344 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc344 = true := base_okH LibAOmega6Q5R25C06.ok344

def hc346 : HCert := HCert.base LibAOmega6Q5R25C06.c346
theorem hok346 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc346 = true := base_okH LibAOmega6Q5R25C06.ok346

def hc348 : HCert := HCert.base LibAOmega6Q5R25C06.c348
theorem hok348 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc348 = true := base_okH LibAOmega6Q5R25C06.ok348

def hc350 : HCert := HCert.base LibAOmega6Q5R25C06.c350
theorem hok350 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc350 = true := base_okH LibAOmega6Q5R25C06.ok350

def hc352 : HCert := HCert.base LibAOmega6Q5R25C06.c352
theorem hok352 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 4, (some 4)⟩, ⟨276, none, 1, none⟩] hc352 = true := base_okH LibAOmega6Q5R25C06.ok352

def hc354 : HCert := HCert.base LibAOmega6Q5R25C06.c354
theorem hok354 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 5, (some 5)⟩, ⟨276, none, 1, none⟩] hc354 = true := base_okH LibAOmega6Q5R25C06.ok354

def hc356 : HCert := HCert.base LibAOmega6Q5R25C06.c356
theorem hok356 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc356 = true := base_okH LibAOmega6Q5R25C06.ok356

def hc358 : HCert := HCert.base LibAOmega6Q5R25C06.c358
theorem hok358 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc358 = true := base_okH LibAOmega6Q5R25C06.ok358

def hc360 : HCert := HCert.base LibAOmega6Q5R25C06.c360
theorem hok360 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc360 = true := base_okH LibAOmega6Q5R25C06.ok360

def hc362 : HCert := HCert.base LibAOmega6Q5R25C06.c362
theorem hok362 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc362 = true := base_okH LibAOmega6Q5R25C06.ok362

def hc365 : HCert := HCert.base LibAOmega6Q5R25C06.c365
theorem hok365 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨276, (some 553), 1, none⟩] hc365 = true := base_okH LibAOmega6Q5R25C06.ok365

def hc367 : HCert := HCert.base LibAOmega6Q5R25C06.c367
theorem hok367 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨554, (some 555), 1, none⟩] hc367 = true := base_okH LibAOmega6Q5R25C06.ok367

def hc369 : HCert := HCert.base LibAOmega6Q5R25C06.c369
theorem hok369 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨556, (some 1113), 1, none⟩] hc369 = true := base_okH LibAOmega6Q5R25C06.ok369

def hc371 : HCert := HCert.base LibAOmega6Q5R25C06.c371
theorem hok371 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1114, (some 1115), 1, none⟩] hc371 = true := base_okH LibAOmega6Q5R25C06.ok371

def hc373 : HCert := HCert.base LibAOmega6Q5R25C06.c373
theorem hok373 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1116, (some 2233), 1, none⟩] hc373 = true := base_okH LibAOmega6Q5R25C06.ok373

def hc375 : HCert := HCert.base LibAOmega6Q5R25C06.c375
theorem hok375 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2234, (some 2235), 1, none⟩] hc375 = true := base_okH LibAOmega6Q5R25C06.ok375

def hc377 : HCert := HCert.base LibAOmega6Q5R25C06.c377
theorem hok377 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2236, (some 4473), 1, none⟩] hc377 = true := base_okH LibAOmega6Q5R25C06.ok377

def hc379 : HCert := HCert.base LibAOmega6Q5R25C06.c379
theorem hok379 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4474, (some 4479), 1, none⟩] hc379 = true := base_okH LibAOmega6Q5R25C06.ok379

def hc381 : HCert := HCert.base LibAOmega6Q5R25C06.c381
theorem hok381 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4480, (some 8961), 1, none⟩] hc381 = true := base_okH LibAOmega6Q5R25C06.ok381

def hc383 : HCert := HCert.base LibAOmega6Q5R25C07.c383
theorem hok383 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨8962, (some 17925), 1, none⟩] hc383 = true := base_okH LibAOmega6Q5R25C07.ok383

def hc384 : HCert := HCert.base LibAOmega6Q5R25C08.c384
theorem hok384 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨17926, none, 1, none⟩] hc384 = true := base_okH LibAOmega6Q5R25C08.ok384

def hc386 : HCert := HCert.base LibAOmega6Q5R25C08.c386
theorem hok386 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 7, (some 7)⟩, ⟨276, none, 1, none⟩] hc386 = true := base_okH LibAOmega6Q5R25C08.ok386

def hc388 : HCert := HCert.base LibAOmega6Q5R25C08.c388
theorem hok388 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨276, (some 553), 1, none⟩] hc388 = true := base_okH LibAOmega6Q5R25C08.ok388

def hc390 : HCert := HCert.base LibAOmega6Q5R25C08.c390
theorem hok390 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨554, (some 555), 1, none⟩] hc390 = true := base_okH LibAOmega6Q5R25C08.ok390

def hc392 : HCert := HCert.base LibAOmega6Q5R25C08.c392
theorem hok392 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨556, (some 1113), 1, none⟩] hc392 = true := base_okH LibAOmega6Q5R25C08.ok392

def hc394 : HCert := HCert.base LibAOmega6Q5R25C08.c394
theorem hok394 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, (some 1115), 1, none⟩] hc394 = true := base_okH LibAOmega6Q5R25C08.ok394

def hc396 : HCert := HCert.base LibAOmega6Q5R25C08.c396
theorem hok396 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, (some 2233), 1, none⟩] hc396 = true := base_okH LibAOmega6Q5R25C08.ok396

def hc398 : HCert := HCert.base LibAOmega6Q5R25C08.c398
theorem hok398 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, (some 2235), 1, none⟩] hc398 = true := base_okH LibAOmega6Q5R25C08.ok398

def hc400 : HCert := HCert.base LibAOmega6Q5R25C08.c400
theorem hok400 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, (some 4473), 1, none⟩] hc400 = true := base_okH LibAOmega6Q5R25C08.ok400

def hc402 : HCert := HCert.base LibAOmega6Q5R25C08.c402
theorem hok402 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4474, (some 4479), 1, none⟩] hc402 = true := base_okH LibAOmega6Q5R25C08.ok402

def hc404 : HCert := HCert.base LibAOmega6Q5R25C08.c404
theorem hok404 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4480, (some 8961), 1, none⟩] hc404 = true := base_okH LibAOmega6Q5R25C08.ok404

def hc406 : HCert := HCert.base LibAOmega6Q5R25C09.c406
theorem hok406 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨8962, (some 17925), 1, none⟩] hc406 = true := base_okH LibAOmega6Q5R25C09.ok406

def hc407 : HCert := HCert.base LibAOmega6Q5R25C10.c407
theorem hok407 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨17926, none, 1, none⟩] hc407 = true := base_okH LibAOmega6Q5R25C10.ok407

def hc408 : HCert := HCert.base LibAOmega6Q5R25C10.c408
theorem hok408 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc408 = true := base_okH LibAOmega6Q5R25C10.ok408

def hc409 : HCert := HCert.base LibAOmega6Q5R25C10.c409
theorem hok409 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc409 = true := base_okH LibAOmega6Q5R25C10.ok409

def hc411 : HCert := HCert.base LibAOmega6Q5R25C10.c411
theorem hok411 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨24, none, 1, none⟩] hc411 = true := base_okH LibAOmega6Q5R25C10.ok411

def hc413 : HCert := HCert.base LibAOmega6Q5R25C10.c413
theorem hok413 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨24, none, 1, none⟩] hc413 = true := base_okH LibAOmega6Q5R25C10.ok413

def hc415 : HCert := HCert.base LibAOmega6Q5R25C10.c415
theorem hok415 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨24, none, 1, none⟩] hc415 = true := base_okH LibAOmega6Q5R25C10.ok415

def hc417 : HCert := HCert.base LibAOmega6Q5R25C10.c417
theorem hok417 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨24, none, 1, none⟩] hc417 = true := base_okH LibAOmega6Q5R25C10.ok417

def hc419 : HCert := HCert.base LibAOmega6Q5R25C10.c419
theorem hok419 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨24, none, 1, none⟩] hc419 = true := base_okH LibAOmega6Q5R25C10.ok419

def hc421 : HCert := HCert.base LibAOmega6Q5R25C10.c421
theorem hok421 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨24, none, 1, none⟩] hc421 = true := base_okH LibAOmega6Q5R25C10.ok421

def hc423 : HCert := HCert.base LibAOmega6Q5R25C10.c423
theorem hok423 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨24, none, 1, none⟩] hc423 = true := base_okH LibAOmega6Q5R25C10.ok423

def hc425 : HCert := HCert.base LibAOmega6Q5R25C11.c425
theorem hok425 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨24, none, 1, none⟩] hc425 = true := base_okH LibAOmega6Q5R25C11.ok425

def hc427 : HCert := HCert.base LibAOmega6Q5R25C11.c427
theorem hok427 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨24, none, 1, none⟩] hc427 = true := base_okH LibAOmega6Q5R25C11.ok427

def hc429 : HCert := HCert.base LibAOmega6Q5R25C11.c429
theorem hok429 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨24, none, 1, none⟩] hc429 = true := base_okH LibAOmega6Q5R25C11.ok429

def hc431 : HCert := HCert.base LibAOmega6Q5R25C11.c431
theorem hok431 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨24, none, 1, none⟩] hc431 = true := base_okH LibAOmega6Q5R25C11.ok431

def hc433 : HCert := HCert.base LibAOmega6Q5R25C11.c433
theorem hok433 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨24, none, 1, none⟩] hc433 = true := base_okH LibAOmega6Q5R25C11.ok433

def hc435 : HCert := HCert.base LibAOmega6Q5R25C11.c435
theorem hok435 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨24, none, 1, none⟩] hc435 = true := base_okH LibAOmega6Q5R25C11.ok435

def hc437 : HCert := HCert.base LibAOmega6Q5R25C11.c437
theorem hok437 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨24, none, 1, none⟩] hc437 = true := base_okH LibAOmega6Q5R25C11.ok437

def hc439 : HCert := HCert.base LibAOmega6Q5R25C11.c439
theorem hok439 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨24, none, 1, none⟩] hc439 = true := base_okH LibAOmega6Q5R25C11.ok439

def hc441 : HCert := HCert.base LibAOmega6Q5R25C11.c441
theorem hok441 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨24, none, 1, none⟩] hc441 = true := base_okH LibAOmega6Q5R25C11.ok441

def hc443 : HCert := HCert.base LibAOmega6Q5R25C11.c443
theorem hok443 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨24, none, 1, none⟩] hc443 = true := base_okH LibAOmega6Q5R25C11.ok443

def hc445 : HCert := HCert.base LibAOmega6Q5R25C11.c445
theorem hok445 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨24, none, 1, none⟩] hc445 = true := base_okH LibAOmega6Q5R25C11.ok445

def hc447 : HCert := HCert.base LibAOmega6Q5R25C11.c447
theorem hok447 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨24, none, 1, none⟩] hc447 = true := base_okH LibAOmega6Q5R25C11.ok447

def hc449 : HCert := HCert.base LibAOmega6Q5R25C11.c449
theorem hok449 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨24, none, 1, none⟩] hc449 = true := base_okH LibAOmega6Q5R25C11.ok449

def hc451 : HCert := HCert.base LibAOmega6Q5R25C11.c451
theorem hok451 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨24, none, 1, none⟩] hc451 = true := base_okH LibAOmega6Q5R25C11.ok451

def hc453 : HCert := HCert.base LibAOmega6Q5R25C11.c453
theorem hok453 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨24, none, 1, none⟩] hc453 = true := base_okH LibAOmega6Q5R25C11.ok453

def hc455 : HCert := HCert.base LibAOmega6Q5R25C11.c455
theorem hok455 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨24, none, 1, none⟩] hc455 = true := base_okH LibAOmega6Q5R25C11.ok455

def hc457 : HCert := HCert.base LibAOmega6Q5R25C11.c457
theorem hok457 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨24, none, 1, none⟩] hc457 = true := base_okH LibAOmega6Q5R25C11.ok457

def hc459 : HCert := HCert.base LibAOmega6Q5R25C11.c459
theorem hok459 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨24, none, 1, none⟩] hc459 = true := base_okH LibAOmega6Q5R25C11.ok459

def hc461 : HCert := HCert.base LibAOmega6Q5R25C11.c461
theorem hok461 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨24, none, 1, none⟩] hc461 = true := base_okH LibAOmega6Q5R25C11.ok461

def hc463 : HCert := HCert.base LibAOmega6Q5R25C11.c463
theorem hok463 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨24, none, 1, none⟩] hc463 = true := base_okH LibAOmega6Q5R25C11.ok463

def hc465 : HCert := HCert.base LibAOmega6Q5R25C11.c465
theorem hok465 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨24, none, 1, none⟩] hc465 = true := base_okH LibAOmega6Q5R25C11.ok465

def hc467 : HCert := HCert.base LibAOmega6Q5R25C11.c467
theorem hok467 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨24, none, 1, none⟩] hc467 = true := base_okH LibAOmega6Q5R25C11.ok467

def hc469 : HCert := HCert.base LibAOmega6Q5R25C11.c469
theorem hok469 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨24, none, 1, none⟩] hc469 = true := base_okH LibAOmega6Q5R25C11.ok469

def hc471 : HCert := HCert.base LibAOmega6Q5R25C11.c471
theorem hok471 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨24, none, 1, none⟩] hc471 = true := base_okH LibAOmega6Q5R25C11.ok471

def hc473 : HCert := HCert.base LibAOmega6Q5R25C11.c473
theorem hok473 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨24, none, 1, none⟩] hc473 = true := base_okH LibAOmega6Q5R25C11.ok473

def hc475 : HCert := HCert.base LibAOmega6Q5R25C11.c475
theorem hok475 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨24, none, 1, none⟩] hc475 = true := base_okH LibAOmega6Q5R25C11.ok475

def hc477 : HCert := HCert.base LibAOmega6Q5R25C11.c477
theorem hok477 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨24, none, 1, none⟩] hc477 = true := base_okH LibAOmega6Q5R25C11.ok477

def hc479 : HCert := HCert.base LibAOmega6Q5R25C11.c479
theorem hok479 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨24, none, 1, none⟩] hc479 = true := base_okH LibAOmega6Q5R25C11.ok479

def hc481 : HCert := HCert.base LibAOmega6Q5R25C11.c481
theorem hok481 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨24, none, 1, none⟩] hc481 = true := base_okH LibAOmega6Q5R25C11.ok481

def hc483 : HCert := HCert.base LibAOmega6Q5R25C11.c483
theorem hok483 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨24, none, 1, none⟩] hc483 = true := base_okH LibAOmega6Q5R25C11.ok483

def hc485 : HCert := HCert.base LibAOmega6Q5R25C11.c485
theorem hok485 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨24, none, 1, none⟩] hc485 = true := base_okH LibAOmega6Q5R25C11.ok485

def hc487 : HCert := HCert.base LibAOmega6Q5R25C11.c487
theorem hok487 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨24, none, 1, none⟩] hc487 = true := base_okH LibAOmega6Q5R25C11.ok487

def hc489 : HCert := HCert.base LibAOmega6Q5R25C11.c489
theorem hok489 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨24, none, 1, none⟩] hc489 = true := base_okH LibAOmega6Q5R25C11.ok489

def hc491 : HCert := HCert.base LibAOmega6Q5R25C11.c491
theorem hok491 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨24, none, 1, none⟩] hc491 = true := base_okH LibAOmega6Q5R25C11.ok491

def hc493 : HCert := HCert.base LibAOmega6Q5R25C11.c493
theorem hok493 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨24, none, 1, none⟩] hc493 = true := base_okH LibAOmega6Q5R25C11.ok493

def hc495 : HCert := HCert.base LibAOmega6Q5R25C11.c495
theorem hok495 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨24, none, 1, none⟩] hc495 = true := base_okH LibAOmega6Q5R25C11.ok495

def hc497 : HCert := HCert.base LibAOmega6Q5R25C11.c497
theorem hok497 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨24, none, 1, none⟩] hc497 = true := base_okH LibAOmega6Q5R25C11.ok497

def hc499 : HCert := HCert.base LibAOmega6Q5R25C11.c499
theorem hok499 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨24, none, 1, none⟩] hc499 = true := base_okH LibAOmega6Q5R25C11.ok499

def hc501 : HCert := HCert.base LibAOmega6Q5R25C11.c501
theorem hok501 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨24, none, 1, none⟩] hc501 = true := base_okH LibAOmega6Q5R25C11.ok501

def hc503 : HCert := HCert.base LibAOmega6Q5R25C11.c503
theorem hok503 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨24, none, 1, none⟩] hc503 = true := base_okH LibAOmega6Q5R25C11.ok503

def hc505 : HCert := HCert.base LibAOmega6Q5R25C11.c505
theorem hok505 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨24, none, 1, none⟩] hc505 = true := base_okH LibAOmega6Q5R25C11.ok505

def hc507 : HCert := HCert.base LibAOmega6Q5R25C11.c507
theorem hok507 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨24, none, 1, none⟩] hc507 = true := base_okH LibAOmega6Q5R25C11.ok507

def hc509 : HCert := HCert.base LibAOmega6Q5R25C11.c509
theorem hok509 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨24, none, 1, none⟩] hc509 = true := base_okH LibAOmega6Q5R25C11.ok509

def hc511 : HCert := HCert.base LibAOmega6Q5R25C11.c511
theorem hok511 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨24, none, 1, none⟩] hc511 = true := base_okH LibAOmega6Q5R25C11.ok511

def hc513 : HCert := HCert.base LibAOmega6Q5R25C11.c513
theorem hok513 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨24, none, 1, none⟩] hc513 = true := base_okH LibAOmega6Q5R25C11.ok513

def hc515 : HCert := HCert.base LibAOmega6Q5R25C11.c515
theorem hok515 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨24, none, 1, none⟩] hc515 = true := base_okH LibAOmega6Q5R25C11.ok515

def hc517 : HCert := HCert.base LibAOmega6Q5R25C11.c517
theorem hok517 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨24, none, 1, none⟩] hc517 = true := base_okH LibAOmega6Q5R25C11.ok517

def hc519 : HCert := HCert.base LibAOmega6Q5R25C11.c519
theorem hok519 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨24, none, 1, none⟩] hc519 = true := base_okH LibAOmega6Q5R25C11.ok519

def hc521 : HCert := HCert.base LibAOmega6Q5R25C11.c521
theorem hok521 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨24, none, 1, none⟩] hc521 = true := base_okH LibAOmega6Q5R25C11.ok521

def hc523 : HCert := HCert.base LibAOmega6Q5R25C11.c523
theorem hok523 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨443, (some 447), 1, none⟩, ⟨24, none, 1, none⟩] hc523 = true := base_okH LibAOmega6Q5R25C11.ok523

def hc525 : HCert := HCert.base LibAOmega6Q5R25C11.c525
theorem hok525 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨24, none, 1, none⟩] hc525 = true := base_okH LibAOmega6Q5R25C11.ok525

def hc527 : HCert := HCert.base LibAOmega6Q5R25C11.c527
theorem hok527 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨449, (some 455), 1, none⟩, ⟨24, none, 1, none⟩] hc527 = true := base_okH LibAOmega6Q5R25C11.ok527

def hc529 : HCert := HCert.base LibAOmega6Q5R25C11.c529
theorem hok529 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨24, none, 1, none⟩] hc529 = true := base_okH LibAOmega6Q5R25C11.ok529

def hc531 : HCert := HCert.base LibAOmega6Q5R25C11.c531
theorem hok531 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨457, (some 459), 1, none⟩, ⟨24, none, 1, none⟩] hc531 = true := base_okH LibAOmega6Q5R25C11.ok531

def hc533 : HCert := HCert.base LibAOmega6Q5R25C11.c533
theorem hok533 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨24, none, 1, none⟩] hc533 = true := base_okH LibAOmega6Q5R25C11.ok533

def hc535 : HCert := HCert.base LibAOmega6Q5R25C11.c535
theorem hok535 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨461, (some 461), 1, none⟩, ⟨24, none, 1, none⟩] hc535 = true := base_okH LibAOmega6Q5R25C11.ok535

def hc537 : HCert := HCert.base LibAOmega6Q5R25C11.c537
theorem hok537 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨24, none, 1, none⟩] hc537 = true := base_okH LibAOmega6Q5R25C11.ok537

def hc539 : HCert := HCert.base LibAOmega6Q5R25C11.c539
theorem hok539 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨463, (some 465), 1, none⟩, ⟨24, none, 1, none⟩] hc539 = true := base_okH LibAOmega6Q5R25C11.ok539

def hc541 : HCert := HCert.base LibAOmega6Q5R25C11.c541
theorem hok541 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨24, none, 1, none⟩] hc541 = true := base_okH LibAOmega6Q5R25C11.ok541

def hc543 : HCert := HCert.base LibAOmega6Q5R25C11.c543
theorem hok543 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨467, (some 477), 1, none⟩, ⟨24, none, 1, none⟩] hc543 = true := base_okH LibAOmega6Q5R25C11.ok543

def hc545 : HCert := HCert.base LibAOmega6Q5R25C11.c545
theorem hok545 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨24, none, 1, none⟩] hc545 = true := base_okH LibAOmega6Q5R25C11.ok545

def hc547 : HCert := HCert.base LibAOmega6Q5R25C11.c547
theorem hok547 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨479, (some 485), 1, none⟩, ⟨24, none, 1, none⟩] hc547 = true := base_okH LibAOmega6Q5R25C11.ok547

def hc549 : HCert := HCert.base LibAOmega6Q5R25C11.c549
theorem hok549 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨486, (some 486), 1, none⟩, ⟨24, none, 1, none⟩] hc549 = true := base_okH LibAOmega6Q5R25C11.ok549

def hc551 : HCert := HCert.base LibAOmega6Q5R25C11.c551
theorem hok551 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨487, (some 489), 1, none⟩, ⟨24, none, 1, none⟩] hc551 = true := base_okH LibAOmega6Q5R25C11.ok551

def hc553 : HCert := HCert.base LibAOmega6Q5R25C11.c553
theorem hok553 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨490, (some 490), 1, none⟩, ⟨24, none, 1, none⟩] hc553 = true := base_okH LibAOmega6Q5R25C11.ok553

def hc555 : HCert := HCert.base LibAOmega6Q5R25C11.c555
theorem hok555 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨491, (some 497), 1, none⟩, ⟨24, none, 1, none⟩] hc555 = true := base_okH LibAOmega6Q5R25C11.ok555

def hc557 : HCert := HCert.base LibAOmega6Q5R25C11.c557
theorem hok557 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨498, (some 498), 1, none⟩, ⟨24, none, 1, none⟩] hc557 = true := base_okH LibAOmega6Q5R25C11.ok557

def hc559 : HCert := HCert.base LibAOmega6Q5R25C11.c559
theorem hok559 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨499, (some 501), 1, none⟩, ⟨24, none, 1, none⟩] hc559 = true := base_okH LibAOmega6Q5R25C11.ok559

def hc561 : HCert := HCert.base LibAOmega6Q5R25C11.c561
theorem hok561 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨502, (some 502), 1, none⟩, ⟨24, none, 1, none⟩] hc561 = true := base_okH LibAOmega6Q5R25C11.ok561

def hc563 : HCert := HCert.base LibAOmega6Q5R25C11.c563
theorem hok563 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨503, (some 507), 1, none⟩, ⟨24, none, 1, none⟩] hc563 = true := base_okH LibAOmega6Q5R25C11.ok563

def hc565 : HCert := HCert.base LibAOmega6Q5R25C11.c565
theorem hok565 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨508, (some 508), 1, none⟩, ⟨24, none, 1, none⟩] hc565 = true := base_okH LibAOmega6Q5R25C11.ok565

def hc567 : HCert := HCert.base LibAOmega6Q5R25C11.c567
theorem hok567 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨509, (some 519), 1, none⟩, ⟨24, none, 1, none⟩] hc567 = true := base_okH LibAOmega6Q5R25C11.ok567

def hc569 : HCert := HCert.base LibAOmega6Q5R25C11.c569
theorem hok569 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨520, (some 520), 1, none⟩, ⟨24, none, 1, none⟩] hc569 = true := base_okH LibAOmega6Q5R25C11.ok569

def hc571 : HCert := HCert.base LibAOmega6Q5R25C11.c571
theorem hok571 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨521, (some 521), 1, none⟩, ⟨24, none, 1, none⟩] hc571 = true := base_okH LibAOmega6Q5R25C11.ok571

def hc573 : HCert := HCert.base LibAOmega6Q5R25C11.c573
theorem hok573 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨522, (some 522), 1, none⟩, ⟨24, none, 1, none⟩] hc573 = true := base_okH LibAOmega6Q5R25C11.ok573

def hc575 : HCert := HCert.base LibAOmega6Q5R25C11.c575
theorem hok575 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨523, (some 539), 1, none⟩, ⟨24, none, 1, none⟩] hc575 = true := base_okH LibAOmega6Q5R25C11.ok575

def hc577 : HCert := HCert.base LibAOmega6Q5R25C11.c577
theorem hok577 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨540, (some 540), 1, none⟩, ⟨24, none, 1, none⟩] hc577 = true := base_okH LibAOmega6Q5R25C11.ok577

def hc579 : HCert := HCert.base LibAOmega6Q5R25C11.c579
theorem hok579 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨541, (some 545), 1, none⟩, ⟨24, none, 1, none⟩] hc579 = true := base_okH LibAOmega6Q5R25C11.ok579

def hc581 : HCert := HCert.base LibAOmega6Q5R25C11.c581
theorem hok581 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨546, (some 546), 1, none⟩, ⟨24, none, 1, none⟩] hc581 = true := base_okH LibAOmega6Q5R25C11.ok581

def hc583 : HCert := HCert.base LibAOmega6Q5R25C11.c583
theorem hok583 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨547, (some 555), 1, none⟩, ⟨24, none, 1, none⟩] hc583 = true := base_okH LibAOmega6Q5R25C11.ok583

def hc585 : HCert := HCert.base LibAOmega6Q5R25C11.c585
theorem hok585 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨556, (some 556), 1, none⟩, ⟨24, none, 1, none⟩] hc585 = true := base_okH LibAOmega6Q5R25C11.ok585

def hc587 : HCert := HCert.base LibAOmega6Q5R25C11.c587
theorem hok587 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨557, (some 561), 1, none⟩, ⟨24, none, 1, none⟩] hc587 = true := base_okH LibAOmega6Q5R25C11.ok587

def hc589 : HCert := HCert.base LibAOmega6Q5R25C11.c589
theorem hok589 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨562, (some 562), 1, none⟩, ⟨24, none, 1, none⟩] hc589 = true := base_okH LibAOmega6Q5R25C11.ok589

def hc591 : HCert := HCert.base LibAOmega6Q5R25C11.c591
theorem hok591 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨563, (some 567), 1, none⟩, ⟨24, none, 1, none⟩] hc591 = true := base_okH LibAOmega6Q5R25C11.ok591

def hc593 : HCert := HCert.base LibAOmega6Q5R25C11.c593
theorem hok593 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨568, (some 568), 1, none⟩, ⟨24, none, 1, none⟩] hc593 = true := base_okH LibAOmega6Q5R25C11.ok593

def hc595 : HCert := HCert.base LibAOmega6Q5R25C11.c595
theorem hok595 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨569, (some 569), 1, none⟩, ⟨24, none, 1, none⟩] hc595 = true := base_okH LibAOmega6Q5R25C11.ok595

def hc597 : HCert := HCert.base LibAOmega6Q5R25C11.c597
theorem hok597 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨570, (some 570), 1, none⟩, ⟨24, none, 1, none⟩] hc597 = true := base_okH LibAOmega6Q5R25C11.ok597

def hc599 : HCert := HCert.base LibAOmega6Q5R25C11.c599
theorem hok599 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨571, (some 575), 1, none⟩, ⟨24, none, 1, none⟩] hc599 = true := base_okH LibAOmega6Q5R25C11.ok599

def hc601 : HCert := HCert.base LibAOmega6Q5R25C11.c601
theorem hok601 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨576, (some 576), 1, none⟩, ⟨24, none, 1, none⟩] hc601 = true := base_okH LibAOmega6Q5R25C11.ok601

def hc603 : HCert := HCert.base LibAOmega6Q5R25C11.c603
theorem hok603 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨577, (some 585), 1, none⟩, ⟨24, none, 1, none⟩] hc603 = true := base_okH LibAOmega6Q5R25C11.ok603

def hc605 : HCert := HCert.base LibAOmega6Q5R25C11.c605
theorem hok605 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨586, (some 586), 1, none⟩, ⟨24, none, 1, none⟩] hc605 = true := base_okH LibAOmega6Q5R25C11.ok605

def hc607 : HCert := HCert.base LibAOmega6Q5R25C11.c607
theorem hok607 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨587, (some 591), 1, none⟩, ⟨24, none, 1, none⟩] hc607 = true := base_okH LibAOmega6Q5R25C11.ok607

def hc609 : HCert := HCert.base LibAOmega6Q5R25C11.c609
theorem hok609 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨592, (some 592), 1, none⟩, ⟨24, none, 1, none⟩] hc609 = true := base_okH LibAOmega6Q5R25C11.ok609

def hc611 : HCert := HCert.base LibAOmega6Q5R25C11.c611
theorem hok611 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨593, (some 597), 1, none⟩, ⟨24, none, 1, none⟩] hc611 = true := base_okH LibAOmega6Q5R25C11.ok611

def hc613 : HCert := HCert.base LibAOmega6Q5R25C11.c613
theorem hok613 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨598, (some 598), 1, none⟩, ⟨24, none, 1, none⟩] hc613 = true := base_okH LibAOmega6Q5R25C11.ok613

def hc615 : HCert := HCert.base LibAOmega6Q5R25C11.c615
theorem hok615 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨599, (some 599), 1, none⟩, ⟨24, none, 1, none⟩] hc615 = true := base_okH LibAOmega6Q5R25C11.ok615

def hc617 : HCert := HCert.base LibAOmega6Q5R25C11.c617
theorem hok617 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨600, (some 600), 1, none⟩, ⟨24, none, 1, none⟩] hc617 = true := base_okH LibAOmega6Q5R25C11.ok617

def hc619 : HCert := HCert.base LibAOmega6Q5R25C11.c619
theorem hok619 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨601, (some 605), 1, none⟩, ⟨24, none, 1, none⟩] hc619 = true := base_okH LibAOmega6Q5R25C11.ok619

def hc621 : HCert := HCert.base LibAOmega6Q5R25C11.c621
theorem hok621 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨606, (some 606), 1, none⟩, ⟨24, none, 1, none⟩] hc621 = true := base_okH LibAOmega6Q5R25C11.ok621

def hc623 : HCert := HCert.base LibAOmega6Q5R25C11.c623
theorem hok623 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨607, (some 611), 1, none⟩, ⟨24, none, 1, none⟩] hc623 = true := base_okH LibAOmega6Q5R25C11.ok623

def hc625 : HCert := HCert.base LibAOmega6Q5R25C11.c625
theorem hok625 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨612, (some 612), 1, none⟩, ⟨24, none, 1, none⟩] hc625 = true := base_okH LibAOmega6Q5R25C11.ok625

def hc627 : HCert := HCert.base LibAOmega6Q5R25C11.c627
theorem hok627 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨613, (some 615), 1, none⟩, ⟨24, none, 1, none⟩] hc627 = true := base_okH LibAOmega6Q5R25C11.ok627

def hc629 : HCert := HCert.base LibAOmega6Q5R25C11.c629
theorem hok629 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨616, (some 616), 1, none⟩, ⟨24, none, 1, none⟩] hc629 = true := base_okH LibAOmega6Q5R25C11.ok629

def hc631 : HCert := HCert.base LibAOmega6Q5R25C11.c631
theorem hok631 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨617, (some 617), 1, none⟩, ⟨24, none, 1, none⟩] hc631 = true := base_okH LibAOmega6Q5R25C11.ok631

def hc633 : HCert := HCert.base LibAOmega6Q5R25C11.c633
theorem hok633 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨618, (some 618), 1, none⟩, ⟨24, none, 1, none⟩] hc633 = true := base_okH LibAOmega6Q5R25C11.ok633

def hc635 : HCert := HCert.base LibAOmega6Q5R25C11.c635
theorem hok635 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨619, (some 629), 1, none⟩, ⟨24, none, 1, none⟩] hc635 = true := base_okH LibAOmega6Q5R25C11.ok635

def hc637 : HCert := HCert.base LibAOmega6Q5R25C11.c637
theorem hok637 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨630, (some 630), 1, none⟩, ⟨24, none, 1, none⟩] hc637 = true := base_okH LibAOmega6Q5R25C11.ok637

def hc639 : HCert := HCert.base LibAOmega6Q5R25C11.c639
theorem hok639 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨631, (some 639), 1, none⟩, ⟨24, none, 1, none⟩] hc639 = true := base_okH LibAOmega6Q5R25C11.ok639

def hc641 : HCert := HCert.base LibAOmega6Q5R25C11.c641
theorem hok641 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨640, (some 640), 1, none⟩, ⟨24, none, 1, none⟩] hc641 = true := base_okH LibAOmega6Q5R25C11.ok641

def hc643 : HCert := HCert.base LibAOmega6Q5R25C11.c643
theorem hok643 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨641, (some 641), 1, none⟩, ⟨24, none, 1, none⟩] hc643 = true := base_okH LibAOmega6Q5R25C11.ok643

def hc645 : HCert := HCert.base LibAOmega6Q5R25C11.c645
theorem hok645 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨642, (some 642), 1, none⟩, ⟨24, none, 1, none⟩] hc645 = true := base_okH LibAOmega6Q5R25C11.ok645

def hc647 : HCert := HCert.base LibAOmega6Q5R25C11.c647
theorem hok647 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨643, (some 645), 1, none⟩, ⟨24, none, 1, none⟩] hc647 = true := base_okH LibAOmega6Q5R25C11.ok647

def hc649 : HCert := HCert.base LibAOmega6Q5R25C11.c649
theorem hok649 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨646, (some 646), 1, none⟩, ⟨24, none, 1, none⟩] hc649 = true := base_okH LibAOmega6Q5R25C11.ok649

def hc651 : HCert := HCert.base LibAOmega6Q5R25C11.c651
theorem hok651 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨647, (some 651), 1, none⟩, ⟨24, none, 1, none⟩] hc651 = true := base_okH LibAOmega6Q5R25C11.ok651

def hc653 : HCert := HCert.base LibAOmega6Q5R25C11.c653
theorem hok653 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨652, (some 652), 1, none⟩, ⟨24, none, 1, none⟩] hc653 = true := base_okH LibAOmega6Q5R25C11.ok653

def hc655 : HCert := HCert.base LibAOmega6Q5R25C11.c655
theorem hok655 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨653, (some 657), 1, none⟩, ⟨24, none, 1, none⟩] hc655 = true := base_okH LibAOmega6Q5R25C11.ok655

def hc657 : HCert := HCert.base LibAOmega6Q5R25C11.c657
theorem hok657 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨658, (some 658), 1, none⟩, ⟨24, none, 1, none⟩] hc657 = true := base_okH LibAOmega6Q5R25C11.ok657

def hc659 : HCert := HCert.base LibAOmega6Q5R25C11.c659
theorem hok659 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨659, (some 659), 1, none⟩, ⟨24, none, 1, none⟩] hc659 = true := base_okH LibAOmega6Q5R25C11.ok659

def hc661 : HCert := HCert.base LibAOmega6Q5R25C11.c661
theorem hok661 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨660, (some 660), 1, none⟩, ⟨24, none, 1, none⟩] hc661 = true := base_okH LibAOmega6Q5R25C11.ok661

def hc663 : HCert := HCert.base LibAOmega6Q5R25C11.c663
theorem hok663 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨661, (some 671), 1, none⟩, ⟨24, none, 1, none⟩] hc663 = true := base_okH LibAOmega6Q5R25C11.ok663

def hc665 : HCert := HCert.base LibAOmega6Q5R25C11.c665
theorem hok665 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨672, (some 672), 1, none⟩, ⟨24, none, 1, none⟩] hc665 = true := base_okH LibAOmega6Q5R25C11.ok665

def hc667 : HCert := HCert.base LibAOmega6Q5R25C11.c667
theorem hok667 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨673, (some 675), 1, none⟩, ⟨24, none, 1, none⟩] hc667 = true := base_okH LibAOmega6Q5R25C11.ok667

def hc669 : HCert := HCert.base LibAOmega6Q5R25C11.c669
theorem hok669 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨676, (some 676), 1, none⟩, ⟨24, none, 1, none⟩] hc669 = true := base_okH LibAOmega6Q5R25C11.ok669

def hc671 : HCert := HCert.base LibAOmega6Q5R25C11.c671
theorem hok671 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨677, (some 681), 1, none⟩, ⟨24, none, 1, none⟩] hc671 = true := base_okH LibAOmega6Q5R25C11.ok671

def hc673 : HCert := HCert.base LibAOmega6Q5R25C11.c673
theorem hok673 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨682, (some 682), 1, none⟩, ⟨24, none, 1, none⟩] hc673 = true := base_okH LibAOmega6Q5R25C11.ok673

def hc675 : HCert := HCert.base LibAOmega6Q5R25C11.c675
theorem hok675 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨683, (some 689), 1, none⟩, ⟨24, none, 1, none⟩] hc675 = true := base_okH LibAOmega6Q5R25C11.ok675

def hc677 : HCert := HCert.base LibAOmega6Q5R25C11.c677
theorem hok677 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨690, (some 690), 1, none⟩, ⟨24, none, 1, none⟩] hc677 = true := base_okH LibAOmega6Q5R25C11.ok677

def hc679 : HCert := HCert.base LibAOmega6Q5R25C11.c679
theorem hok679 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨691, (some 699), 1, none⟩, ⟨24, none, 1, none⟩] hc679 = true := base_okH LibAOmega6Q5R25C11.ok679

def hc681 : HCert := HCert.base LibAOmega6Q5R25C11.c681
theorem hok681 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨700, (some 700), 1, none⟩, ⟨24, none, 1, none⟩] hc681 = true := base_okH LibAOmega6Q5R25C11.ok681

def hc683 : HCert := HCert.base LibAOmega6Q5R25C11.c683
theorem hok683 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨701, (some 707), 1, none⟩, ⟨24, none, 1, none⟩] hc683 = true := base_okH LibAOmega6Q5R25C11.ok683

def hc685 : HCert := HCert.base LibAOmega6Q5R25C11.c685
theorem hok685 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨708, (some 708), 1, none⟩, ⟨24, none, 1, none⟩] hc685 = true := base_okH LibAOmega6Q5R25C11.ok685

def hc687 : HCert := HCert.base LibAOmega6Q5R25C11.c687
theorem hok687 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨709, (some 717), 1, none⟩, ⟨24, none, 1, none⟩] hc687 = true := base_okH LibAOmega6Q5R25C11.ok687

def hc689 : HCert := HCert.base LibAOmega6Q5R25C11.c689
theorem hok689 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨718, (some 718), 1, none⟩, ⟨24, none, 1, none⟩] hc689 = true := base_okH LibAOmega6Q5R25C11.ok689

def hc691 : HCert := HCert.base LibAOmega6Q5R25C11.c691
theorem hok691 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨719, (some 725), 1, none⟩, ⟨24, none, 1, none⟩] hc691 = true := base_okH LibAOmega6Q5R25C11.ok691

def hc693 : HCert := HCert.base LibAOmega6Q5R25C11.c693
theorem hok693 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨726, (some 726), 1, none⟩, ⟨24, none, 1, none⟩] hc693 = true := base_okH LibAOmega6Q5R25C11.ok693

def hc695 : HCert := HCert.base LibAOmega6Q5R25C11.c695
theorem hok695 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨727, (some 731), 1, none⟩, ⟨24, none, 1, none⟩] hc695 = true := base_okH LibAOmega6Q5R25C11.ok695

def hc697 : HCert := HCert.base LibAOmega6Q5R25C11.c697
theorem hok697 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨732, (some 732), 1, none⟩, ⟨24, none, 1, none⟩] hc697 = true := base_okH LibAOmega6Q5R25C11.ok697

def hc699 : HCert := HCert.base LibAOmega6Q5R25C11.c699
theorem hok699 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨733, (some 737), 1, none⟩, ⟨24, none, 1, none⟩] hc699 = true := base_okH LibAOmega6Q5R25C11.ok699

def hc701 : HCert := HCert.base LibAOmega6Q5R25C11.c701
theorem hok701 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨738, (some 738), 1, none⟩, ⟨24, none, 1, none⟩] hc701 = true := base_okH LibAOmega6Q5R25C11.ok701

def hc703 : HCert := HCert.base LibAOmega6Q5R25C11.c703
theorem hok703 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨739, (some 741), 1, none⟩, ⟨24, none, 1, none⟩] hc703 = true := base_okH LibAOmega6Q5R25C11.ok703

def hc705 : HCert := HCert.base LibAOmega6Q5R25C11.c705
theorem hok705 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨742, (some 742), 1, none⟩, ⟨24, none, 1, none⟩] hc705 = true := base_okH LibAOmega6Q5R25C11.ok705

def hc707 : HCert := HCert.base LibAOmega6Q5R25C11.c707
theorem hok707 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨743, (some 749), 1, none⟩, ⟨24, none, 1, none⟩] hc707 = true := base_okH LibAOmega6Q5R25C11.ok707

def hc709 : HCert := HCert.base LibAOmega6Q5R25C11.c709
theorem hok709 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨750, (some 750), 1, none⟩, ⟨24, none, 1, none⟩] hc709 = true := base_okH LibAOmega6Q5R25C11.ok709

def hc711 : HCert := HCert.base LibAOmega6Q5R25C11.c711
theorem hok711 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨751, (some 755), 1, none⟩, ⟨24, none, 1, none⟩] hc711 = true := base_okH LibAOmega6Q5R25C11.ok711

def hc713 : HCert := HCert.base LibAOmega6Q5R25C11.c713
theorem hok713 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨756, (some 756), 1, none⟩, ⟨24, none, 1, none⟩] hc713 = true := base_okH LibAOmega6Q5R25C11.ok713

def hc715 : HCert := HCert.base LibAOmega6Q5R25C11.c715
theorem hok715 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨757, (some 759), 1, none⟩, ⟨24, none, 1, none⟩] hc715 = true := base_okH LibAOmega6Q5R25C11.ok715

def hc717 : HCert := HCert.base LibAOmega6Q5R25C11.c717
theorem hok717 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨760, (some 760), 1, none⟩, ⟨24, none, 1, none⟩] hc717 = true := base_okH LibAOmega6Q5R25C11.ok717

def hc719 : HCert := HCert.base LibAOmega6Q5R25C11.c719
theorem hok719 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨761, (some 767), 1, none⟩, ⟨24, none, 1, none⟩] hc719 = true := base_okH LibAOmega6Q5R25C11.ok719

def hc721 : HCert := HCert.base LibAOmega6Q5R25C11.c721
theorem hok721 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨768, (some 768), 1, none⟩, ⟨24, none, 1, none⟩] hc721 = true := base_okH LibAOmega6Q5R25C11.ok721

def hc723 : HCert := HCert.base LibAOmega6Q5R25C11.c723
theorem hok723 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨769, (some 771), 1, none⟩, ⟨24, none, 1, none⟩] hc723 = true := base_okH LibAOmega6Q5R25C11.ok723

def hc725 : HCert := HCert.base LibAOmega6Q5R25C11.c725
theorem hok725 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨772, (some 772), 1, none⟩, ⟨24, none, 1, none⟩] hc725 = true := base_okH LibAOmega6Q5R25C11.ok725

def hc727 : HCert := HCert.base LibAOmega6Q5R25C11.c727
theorem hok727 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨773, (some 785), 1, none⟩, ⟨24, none, 1, none⟩] hc727 = true := base_okH LibAOmega6Q5R25C11.ok727

def hc729 : HCert := HCert.base LibAOmega6Q5R25C11.c729
theorem hok729 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨786, (some 786), 1, none⟩, ⟨24, none, 1, none⟩] hc729 = true := base_okH LibAOmega6Q5R25C11.ok729

def hc731 : HCert := HCert.base LibAOmega6Q5R25C11.c731
theorem hok731 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨787, (some 795), 1, none⟩, ⟨24, none, 1, none⟩] hc731 = true := base_okH LibAOmega6Q5R25C11.ok731

def hc733 : HCert := HCert.base LibAOmega6Q5R25C11.c733
theorem hok733 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨796, (some 796), 1, none⟩, ⟨24, none, 1, none⟩] hc733 = true := base_okH LibAOmega6Q5R25C11.ok733

def hc735 : HCert := HCert.base LibAOmega6Q5R25C11.c735
theorem hok735 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨797, (some 807), 1, none⟩, ⟨24, none, 1, none⟩] hc735 = true := base_okH LibAOmega6Q5R25C11.ok735

def hc737 : HCert := HCert.base LibAOmega6Q5R25C11.c737
theorem hok737 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨808, (some 808), 1, none⟩, ⟨24, none, 1, none⟩] hc737 = true := base_okH LibAOmega6Q5R25C11.ok737

def hc739 : HCert := HCert.base LibAOmega6Q5R25C11.c739
theorem hok739 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨809, (some 809), 1, none⟩, ⟨24, none, 1, none⟩] hc739 = true := base_okH LibAOmega6Q5R25C11.ok739

def hc741 : HCert := HCert.base LibAOmega6Q5R25C11.c741
theorem hok741 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨810, (some 810), 1, none⟩, ⟨24, none, 1, none⟩] hc741 = true := base_okH LibAOmega6Q5R25C11.ok741

def hc743 : HCert := HCert.base LibAOmega6Q5R25C11.c743
theorem hok743 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨811, (some 819), 1, none⟩, ⟨24, none, 1, none⟩] hc743 = true := base_okH LibAOmega6Q5R25C11.ok743

def hc745 : HCert := HCert.base LibAOmega6Q5R25C11.c745
theorem hok745 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨820, (some 820), 1, none⟩, ⟨24, none, 1, none⟩] hc745 = true := base_okH LibAOmega6Q5R25C11.ok745

def hc747 : HCert := HCert.base LibAOmega6Q5R25C11.c747
theorem hok747 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨821, (some 821), 1, none⟩, ⟨24, none, 1, none⟩] hc747 = true := base_okH LibAOmega6Q5R25C11.ok747

def hc749 : HCert := HCert.base LibAOmega6Q5R25C11.c749
theorem hok749 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨822, (some 822), 1, none⟩, ⟨24, none, 1, none⟩] hc749 = true := base_okH LibAOmega6Q5R25C11.ok749

def hc751 : HCert := HCert.base LibAOmega6Q5R25C11.c751
theorem hok751 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨823, (some 825), 1, none⟩, ⟨24, none, 1, none⟩] hc751 = true := base_okH LibAOmega6Q5R25C11.ok751

def hc753 : HCert := HCert.base LibAOmega6Q5R25C11.c753
theorem hok753 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨826, (some 826), 1, none⟩, ⟨24, none, 1, none⟩] hc753 = true := base_okH LibAOmega6Q5R25C11.ok753

def hc755 : HCert := HCert.base LibAOmega6Q5R25C11.c755
theorem hok755 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨827, (some 827), 1, none⟩, ⟨24, none, 1, none⟩] hc755 = true := base_okH LibAOmega6Q5R25C11.ok755

def hc757 : HCert := HCert.base LibAOmega6Q5R25C11.c757
theorem hok757 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨828, (some 828), 1, none⟩, ⟨24, none, 1, none⟩] hc757 = true := base_okH LibAOmega6Q5R25C11.ok757

def hc759 : HCert := HCert.base LibAOmega6Q5R25C11.c759
theorem hok759 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨829, (some 837), 1, none⟩, ⟨24, none, 1, none⟩] hc759 = true := base_okH LibAOmega6Q5R25C11.ok759

def hc761 : HCert := HCert.base LibAOmega6Q5R25C11.c761
theorem hok761 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨838, (some 838), 1, none⟩, ⟨24, none, 1, none⟩] hc761 = true := base_okH LibAOmega6Q5R25C11.ok761

def hc763 : HCert := HCert.base LibAOmega6Q5R25C11.c763
theorem hok763 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨839, (some 851), 1, none⟩, ⟨24, none, 1, none⟩] hc763 = true := base_okH LibAOmega6Q5R25C11.ok763

def hc765 : HCert := HCert.base LibAOmega6Q5R25C11.c765
theorem hok765 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨852, (some 852), 1, none⟩, ⟨24, none, 1, none⟩] hc765 = true := base_okH LibAOmega6Q5R25C11.ok765

def hc767 : HCert := HCert.base LibAOmega6Q5R25C11.c767
theorem hok767 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨853, (some 855), 1, none⟩, ⟨24, none, 1, none⟩] hc767 = true := base_okH LibAOmega6Q5R25C11.ok767

def hc769 : HCert := HCert.base LibAOmega6Q5R25C11.c769
theorem hok769 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨856, (some 856), 1, none⟩, ⟨24, none, 1, none⟩] hc769 = true := base_okH LibAOmega6Q5R25C11.ok769

def hc771 : HCert := HCert.base LibAOmega6Q5R25C11.c771
theorem hok771 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨857, (some 857), 1, none⟩, ⟨24, none, 1, none⟩] hc771 = true := base_okH LibAOmega6Q5R25C11.ok771

def hc773 : HCert := HCert.base LibAOmega6Q5R25C11.c773
theorem hok773 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨858, (some 858), 1, none⟩, ⟨24, none, 1, none⟩] hc773 = true := base_okH LibAOmega6Q5R25C11.ok773

def hc775 : HCert := HCert.base LibAOmega6Q5R25C11.c775
theorem hok775 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨859, (some 861), 1, none⟩, ⟨24, none, 1, none⟩] hc775 = true := base_okH LibAOmega6Q5R25C11.ok775

def hc777 : HCert := HCert.base LibAOmega6Q5R25C11.c777
theorem hok777 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨862, (some 862), 1, none⟩, ⟨24, none, 1, none⟩] hc777 = true := base_okH LibAOmega6Q5R25C11.ok777

def hc779 : HCert := HCert.base LibAOmega6Q5R25C11.c779
theorem hok779 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨863, (some 875), 1, none⟩, ⟨24, none, 1, none⟩] hc779 = true := base_okH LibAOmega6Q5R25C11.ok779

def hc781 : HCert := HCert.base LibAOmega6Q5R25C11.c781
theorem hok781 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨876, (some 876), 1, none⟩, ⟨24, none, 1, none⟩] hc781 = true := base_okH LibAOmega6Q5R25C11.ok781

def hc783 : HCert := HCert.base LibAOmega6Q5R25C11.c783
theorem hok783 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨877, (some 879), 1, none⟩, ⟨24, none, 1, none⟩] hc783 = true := base_okH LibAOmega6Q5R25C11.ok783

def hc785 : HCert := HCert.base LibAOmega6Q5R25C11.c785
theorem hok785 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨880, (some 880), 1, none⟩, ⟨24, none, 1, none⟩] hc785 = true := base_okH LibAOmega6Q5R25C11.ok785

def hc787 : HCert := HCert.base LibAOmega6Q5R25C11.c787
theorem hok787 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨881, (some 881), 1, none⟩, ⟨24, none, 1, none⟩] hc787 = true := base_okH LibAOmega6Q5R25C11.ok787

def hc789 : HCert := HCert.base LibAOmega6Q5R25C11.c789
theorem hok789 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨882, (some 882), 1, none⟩, ⟨24, none, 1, none⟩] hc789 = true := base_okH LibAOmega6Q5R25C11.ok789

def hc791 : HCert := HCert.base LibAOmega6Q5R25C11.c791
theorem hok791 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨883, (some 885), 1, none⟩, ⟨24, none, 1, none⟩] hc791 = true := base_okH LibAOmega6Q5R25C11.ok791

def hc793 : HCert := HCert.base LibAOmega6Q5R25C11.c793
theorem hok793 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨886, (some 886), 1, none⟩, ⟨24, none, 1, none⟩] hc793 = true := base_okH LibAOmega6Q5R25C11.ok793

def hc795 : HCert := HCert.base LibAOmega6Q5R25C11.c795
theorem hok795 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨887, (some 905), 1, none⟩, ⟨24, none, 1, none⟩] hc795 = true := base_okH LibAOmega6Q5R25C11.ok795

def hc797 : HCert := HCert.base LibAOmega6Q5R25C11.c797
theorem hok797 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨906, (some 906), 1, none⟩, ⟨24, none, 1, none⟩] hc797 = true := base_okH LibAOmega6Q5R25C11.ok797

def hc799 : HCert := HCert.base LibAOmega6Q5R25C11.c799
theorem hok799 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨907, (some 909), 1, none⟩, ⟨24, none, 1, none⟩] hc799 = true := base_okH LibAOmega6Q5R25C11.ok799

def hc801 : HCert := HCert.base LibAOmega6Q5R25C11.c801
theorem hok801 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨910, (some 910), 1, none⟩, ⟨24, none, 1, none⟩] hc801 = true := base_okH LibAOmega6Q5R25C11.ok801

def hc803 : HCert := HCert.base LibAOmega6Q5R25C11.c803
theorem hok803 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨911, (some 917), 1, none⟩, ⟨24, none, 1, none⟩] hc803 = true := base_okH LibAOmega6Q5R25C11.ok803

def hc805 : HCert := HCert.base LibAOmega6Q5R25C11.c805
theorem hok805 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨918, (some 918), 1, none⟩, ⟨24, none, 1, none⟩] hc805 = true := base_okH LibAOmega6Q5R25C11.ok805

def hc807 : HCert := HCert.base LibAOmega6Q5R25C11.c807
theorem hok807 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨919, (some 927), 1, none⟩, ⟨24, none, 1, none⟩] hc807 = true := base_okH LibAOmega6Q5R25C11.ok807

def hc809 : HCert := HCert.base LibAOmega6Q5R25C11.c809
theorem hok809 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨928, (some 928), 1, none⟩, ⟨24, none, 1, none⟩] hc809 = true := base_okH LibAOmega6Q5R25C11.ok809

def hc811 : HCert := HCert.base LibAOmega6Q5R25C11.c811
theorem hok811 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨929, (some 935), 1, none⟩, ⟨24, none, 1, none⟩] hc811 = true := base_okH LibAOmega6Q5R25C11.ok811

def hc813 : HCert := HCert.base LibAOmega6Q5R25C11.c813
theorem hok813 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨936, (some 936), 1, none⟩, ⟨24, none, 1, none⟩] hc813 = true := base_okH LibAOmega6Q5R25C11.ok813

def hc815 : HCert := HCert.base LibAOmega6Q5R25C11.c815
theorem hok815 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨937, (some 939), 1, none⟩, ⟨24, none, 1, none⟩] hc815 = true := base_okH LibAOmega6Q5R25C11.ok815

def hc817 : HCert := HCert.base LibAOmega6Q5R25C11.c817
theorem hok817 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨940, (some 940), 1, none⟩, ⟨24, none, 1, none⟩] hc817 = true := base_okH LibAOmega6Q5R25C11.ok817

def hc819 : HCert := HCert.base LibAOmega6Q5R25C11.c819
theorem hok819 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨941, (some 945), 1, none⟩, ⟨24, none, 1, none⟩] hc819 = true := base_okH LibAOmega6Q5R25C11.ok819

def hc821 : HCert := HCert.base LibAOmega6Q5R25C11.c821
theorem hok821 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨946, (some 946), 1, none⟩, ⟨24, none, 1, none⟩] hc821 = true := base_okH LibAOmega6Q5R25C11.ok821

def hc823 : HCert := HCert.base LibAOmega6Q5R25C11.c823
theorem hok823 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨947, (some 951), 1, none⟩, ⟨24, none, 1, none⟩] hc823 = true := base_okH LibAOmega6Q5R25C11.ok823

def hc825 : HCert := HCert.base LibAOmega6Q5R25C11.c825
theorem hok825 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨952, (some 952), 1, none⟩, ⟨24, none, 1, none⟩] hc825 = true := base_okH LibAOmega6Q5R25C11.ok825

def hc827 : HCert := HCert.base LibAOmega6Q5R25C11.c827
theorem hok827 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨953, (some 965), 1, none⟩, ⟨24, none, 1, none⟩] hc827 = true := base_okH LibAOmega6Q5R25C11.ok827

def hc829 : HCert := HCert.base LibAOmega6Q5R25C11.c829
theorem hok829 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨966, (some 966), 1, none⟩, ⟨24, none, 1, none⟩] hc829 = true := base_okH LibAOmega6Q5R25C11.ok829

def hc831 : HCert := HCert.base LibAOmega6Q5R25C11.c831
theorem hok831 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨967, (some 969), 1, none⟩, ⟨24, none, 1, none⟩] hc831 = true := base_okH LibAOmega6Q5R25C11.ok831

def hc833 : HCert := HCert.base LibAOmega6Q5R25C11.c833
theorem hok833 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨970, (some 970), 1, none⟩, ⟨24, none, 1, none⟩] hc833 = true := base_okH LibAOmega6Q5R25C11.ok833

def hc835 : HCert := HCert.base LibAOmega6Q5R25C11.c835
theorem hok835 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨971, (some 975), 1, none⟩, ⟨24, none, 1, none⟩] hc835 = true := base_okH LibAOmega6Q5R25C11.ok835

def hc837 : HCert := HCert.base LibAOmega6Q5R25C11.c837
theorem hok837 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨976, (some 976), 1, none⟩, ⟨24, none, 1, none⟩] hc837 = true := base_okH LibAOmega6Q5R25C11.ok837

def hc839 : HCert := HCert.base LibAOmega6Q5R25C11.c839
theorem hok839 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨977, (some 981), 1, none⟩, ⟨24, none, 1, none⟩] hc839 = true := base_okH LibAOmega6Q5R25C11.ok839

def hc841 : HCert := HCert.base LibAOmega6Q5R25C11.c841
theorem hok841 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨982, (some 982), 1, none⟩, ⟨24, none, 1, none⟩] hc841 = true := base_okH LibAOmega6Q5R25C11.ok841

def hc843 : HCert := HCert.base LibAOmega6Q5R25C11.c843
theorem hok843 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨983, (some 989), 1, none⟩, ⟨24, none, 1, none⟩] hc843 = true := base_okH LibAOmega6Q5R25C11.ok843

def hc845 : HCert := HCert.base LibAOmega6Q5R25C11.c845
theorem hok845 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨990, (some 990), 1, none⟩, ⟨24, none, 1, none⟩] hc845 = true := base_okH LibAOmega6Q5R25C11.ok845

def hc847 : HCert := HCert.base LibAOmega6Q5R25C11.c847
theorem hok847 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨991, (some 995), 1, none⟩, ⟨24, none, 1, none⟩] hc847 = true := base_okH LibAOmega6Q5R25C11.ok847

def hc849 : HCert := HCert.base LibAOmega6Q5R25C11.c849
theorem hok849 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨996, (some 996), 1, none⟩, ⟨24, none, 1, none⟩] hc849 = true := base_okH LibAOmega6Q5R25C11.ok849

def hc851 : HCert := HCert.base LibAOmega6Q5R25C11.c851
theorem hok851 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨997, (some 999), 1, none⟩, ⟨24, none, 1, none⟩] hc851 = true := base_okH LibAOmega6Q5R25C11.ok851

def hc853 : HCert := HCert.hole
theorem hok853 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨1001, none, 1, none⟩] hc853 = true := hole_okH (by decide)

def hc243 : HCert := HCert.splitP 5 17637 hc244 hc245
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨8818, none, 1, none⟩] hc243 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨8818, none, 1, none⟩] 5 17637 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitP 5 8817 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4408, none, 1, none⟩] hc241 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4408, none, 1, none⟩] 5 8817 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitP 5 4407 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4406, none, 1, none⟩] hc239 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨4406, none, 1, none⟩] 5 4407 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitP 5 4405 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] hc237 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] 5 4405 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitP 5 2201 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] hc235 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] 5 2201 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitP 5 2193 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] hc233 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] 5 2193 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitP 5 1095 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] hc231 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] 5 1095 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitP 5 1093 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] hc229 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] 5 1093 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitP 5 545 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] hc227 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] 5 545 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitP 5 541 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc225 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 5 541 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitE 3 7 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc223 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 7 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitE 3 6 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc221 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 6 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitE 0 7 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc219 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 7 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitE 0 6 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc217 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 6 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 3 5 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc215 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 5 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitE 3 4 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc213 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 4 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitE 0 5 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc211 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 5 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitE 0 4 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc209 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 4 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitE 3 3 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc207 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 3 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitE 3 2 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc205 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 3 2 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitE 0 3 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc203 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 3 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitE 0 2 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] hc201 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 0 2 hc202 hc203 (by decide) hok202 hok203

def hc310 : HCert := HCert.splitP 5 30899 hc311 hc312
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26488, (some 35310), 1, none⟩] hc310 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26488, (some 35310), 1, none⟩] 5 30899 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitP 5 26487 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26484, (some 35310), 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨26484, (some 35310), 1, none⟩] 5 26487 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 5 26483 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, (some 35310), 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, (some 35310), 1, none⟩] 5 26483 hc307 hc308 (by decide) hok307 hok308

def hc305 : HCert := HCert.splitP 5 35310 hc306 hc313
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, (some 35313), 1, none⟩] hc305 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, (some 35313), 1, none⟩] 5 35310 hc306 hc313 (by decide) hok306 hok313

def hc304 : HCert := HCert.splitP 5 35313 hc305 hc314
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17656, none, 1, none⟩] 5 35313 hc305 hc314 (by decide) hok305 hok314

def hc302 : HCert := HCert.splitP 5 17655 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17638, none, 1, none⟩] hc302 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨17638, none, 1, none⟩] 5 17655 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitP 5 17637 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨8818, none, 1, none⟩] hc300 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨8818, none, 1, none⟩] 5 17637 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitP 5 8817 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, none, 1, none⟩] hc298 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, none, 1, none⟩] 5 8817 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitP 5 4407 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4406, none, 1, none⟩] hc296 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4406, none, 1, none⟩] 5 4407 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitP 5 4405 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] hc294 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] 5 4405 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitP 5 2201 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] hc292 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] 5 2201 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitP 5 2193 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] hc290 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] 5 2193 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitP 5 1095 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] hc288 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] 5 1095 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitP 5 1093 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] hc286 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] 5 1093 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitP 5 545 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] hc284 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] 5 545 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitP 5 541 hc283 hc284
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] hc282 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] 5 541 hc283 hc284 (by decide) hok283 hok284

def hc280 : HCert := HCert.splitE 4 7 hc281 hc282
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] hc280 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] 4 7 hc281 hc282 (by decide) hok281 hok282

def hc278 : HCert := HCert.splitE 4 6 hc279 hc280
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc278 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 4 6 hc279 hc280 (by decide) hok279 hok280

def hc276 : HCert := HCert.splitE 3 7 hc277 hc278
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc276 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 3 7 hc277 hc278 (by decide) hok277 hok278

def hc274 : HCert := HCert.splitE 3 6 hc275 hc276
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc274 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 3 6 hc275 hc276 (by decide) hok275 hok276

def hc272 : HCert := HCert.splitE 0 7 hc273 hc274
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc272 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 0 7 hc273 hc274 (by decide) hok273 hok274

def hc270 : HCert := HCert.splitE 0 6 hc271 hc272
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] hc270 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 0 6 hc271 hc272 (by decide) hok271 hok272

def hc268 : HCert := HCert.splitE 4 5 hc269 hc270
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] hc268 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] 4 5 hc269 hc270 (by decide) hok269 hok270

def hc266 : HCert := HCert.splitE 4 4 hc267 hc268
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc266 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 4 4 hc267 hc268 (by decide) hok267 hok268

def hc264 : HCert := HCert.splitE 3 5 hc265 hc266
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc264 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 3 5 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitE 3 4 hc263 hc264
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc262 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 3 4 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitE 0 5 hc261 hc262
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc260 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 0 5 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitE 0 4 hc259 hc260
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] hc258 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 0 4 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitE 4 3 hc257 hc258
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] hc256 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] 4 3 hc257 hc258 (by decide) hok257 hok258

def hc254 : HCert := HCert.splitE 4 2 hc255 hc256
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc254 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 4 2 hc255 hc256 (by decide) hok255 hok256

def hc252 : HCert := HCert.splitE 3 3 hc253 hc254
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc252 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 3 3 hc253 hc254 (by decide) hok253 hok254

def hc250 : HCert := HCert.splitE 3 2 hc251 hc252
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc250 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 3 2 hc251 hc252 (by decide) hok251 hok252

def hc248 : HCert := HCert.splitE 0 3 hc249 hc250
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc248 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 0 3 hc249 hc250 (by decide) hok249 hok250

def hc246 : HCert := HCert.splitE 0 2 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] hc246 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 0 2 hc247 hc248 (by decide) hok247 hok248

def hc200 : HCert := HCert.splitE 4 1 hc201 hc246
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc200 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 4 1 hc201 hc246 (by decide) hok201 hok246

def hc199 : HCert := HCert.splitE 2 1 hc200 hc315
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc199 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 2 1 hc200 hc315 (by decide) hok200 hok315

def hc198 : HCert := HCert.splitE 1 1 hc199 hc316
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc198 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 1 1 hc199 hc316 (by decide) hok199 hok316

def hc196 : HCert := HCert.splitE 3 1 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc196 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 3 1 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitE 0 1 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] hc194 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 0 1 hc195 hc196 (by decide) hok195 hok196

def hc192 : HCert := HCert.splitP 5 269 hc193 hc194
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, none, 1, none⟩] hc192 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨269, none, 1, none⟩] 5 269 hc193 hc194 (by decide) hok193 hok194

def hc191 : HCert := HCert.tight 4 hc192
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨24, none, 1, none⟩] hc191 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨24, none, 1, none⟩] 4 hc192 (by decide) hok192

def hc382 : HCert := HCert.splitP 5 17925 hc383 hc384
theorem hok382 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨8962, none, 1, none⟩] hc382 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨8962, none, 1, none⟩] 5 17925 hc383 hc384 (by decide) hok383 hok384

def hc380 : HCert := HCert.splitP 5 8961 hc381 hc382
theorem hok380 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4480, none, 1, none⟩] hc380 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4480, none, 1, none⟩] 5 8961 hc381 hc382 (by decide) hok381 hok382

def hc378 : HCert := HCert.splitP 5 4479 hc379 hc380
theorem hok378 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4474, none, 1, none⟩] hc378 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨4474, none, 1, none⟩] 5 4479 hc379 hc380 (by decide) hok379 hok380

def hc376 : HCert := HCert.splitP 5 4473 hc377 hc378
theorem hok376 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2236, none, 1, none⟩] hc376 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2236, none, 1, none⟩] 5 4473 hc377 hc378 (by decide) hok377 hok378

def hc374 : HCert := HCert.splitP 5 2235 hc375 hc376
theorem hok374 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2234, none, 1, none⟩] hc374 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2234, none, 1, none⟩] 5 2235 hc375 hc376 (by decide) hok375 hok376

def hc372 : HCert := HCert.splitP 5 2233 hc373 hc374
theorem hok372 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1116, none, 1, none⟩] hc372 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1116, none, 1, none⟩] 5 2233 hc373 hc374 (by decide) hok373 hok374

def hc370 : HCert := HCert.splitP 5 1115 hc371 hc372
theorem hok370 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1114, none, 1, none⟩] hc370 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1114, none, 1, none⟩] 5 1115 hc371 hc372 (by decide) hok371 hok372

def hc368 : HCert := HCert.splitP 5 1113 hc369 hc370
theorem hok368 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨556, none, 1, none⟩] hc368 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨556, none, 1, none⟩] 5 1113 hc369 hc370 (by decide) hok369 hok370

def hc366 : HCert := HCert.splitP 5 555 hc367 hc368
theorem hok366 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨554, none, 1, none⟩] hc366 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨554, none, 1, none⟩] 5 555 hc367 hc368 (by decide) hok367 hok368

def hc364 : HCert := HCert.splitP 5 553 hc365 hc366
theorem hok364 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨276, none, 1, none⟩] hc364 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨276, none, 1, none⟩] 5 553 hc365 hc366 (by decide) hok365 hok366

def hc405 : HCert := HCert.splitP 5 17925 hc406 hc407
theorem hok405 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨8962, none, 1, none⟩] hc405 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨8962, none, 1, none⟩] 5 17925 hc406 hc407 (by decide) hok406 hok407

def hc403 : HCert := HCert.splitP 5 8961 hc404 hc405
theorem hok403 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4480, none, 1, none⟩] hc403 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4480, none, 1, none⟩] 5 8961 hc404 hc405 (by decide) hok404 hok405

def hc401 : HCert := HCert.splitP 5 4479 hc402 hc403
theorem hok401 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4474, none, 1, none⟩] hc401 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨4474, none, 1, none⟩] 5 4479 hc402 hc403 (by decide) hok402 hok403

def hc399 : HCert := HCert.splitP 5 4473 hc400 hc401
theorem hok399 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] hc399 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] 5 4473 hc400 hc401 (by decide) hok400 hok401

def hc397 : HCert := HCert.splitP 5 2235 hc398 hc399
theorem hok397 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] hc397 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] 5 2235 hc398 hc399 (by decide) hok398 hok399

def hc395 : HCert := HCert.splitP 5 2233 hc396 hc397
theorem hok395 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] hc395 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] 5 2233 hc396 hc397 (by decide) hok396 hok397

def hc393 : HCert := HCert.splitP 5 1115 hc394 hc395
theorem hok393 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] hc393 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] 5 1115 hc394 hc395 (by decide) hok394 hok395

def hc391 : HCert := HCert.splitP 5 1113 hc392 hc393
theorem hok391 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] hc391 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] 5 1113 hc392 hc393 (by decide) hok392 hok393

def hc389 : HCert := HCert.splitP 5 555 hc390 hc391
theorem hok389 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] hc389 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] 5 555 hc390 hc391 (by decide) hok390 hok391

def hc387 : HCert := HCert.splitP 5 553 hc388 hc389
theorem hok387 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] hc387 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] 5 553 hc388 hc389 (by decide) hok388 hok389

def hc385 : HCert := HCert.splitE 4 7 hc386 hc387
theorem hok385 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] hc385 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] 4 7 hc386 hc387 (by decide) hok386 hok387

def hc363 : HCert := HCert.splitE 4 6 hc364 hc385
theorem hok363 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc363 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 8, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 4 6 hc364 hc385 (by decide) hok364 hok385

def hc361 : HCert := HCert.splitE 3 7 hc362 hc363
theorem hok361 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc361 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 7, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 3 7 hc362 hc363 (by decide) hok362 hok363

def hc359 : HCert := HCert.splitE 3 6 hc360 hc361
theorem hok359 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc359 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 3 6 hc360 hc361 (by decide) hok360 hok361

def hc357 : HCert := HCert.splitE 0 7 hc358 hc359
theorem hok357 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc357 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 0 7 hc358 hc359 (by decide) hok358 hok359

def hc355 : HCert := HCert.splitE 0 6 hc356 hc357
theorem hok355 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] hc355 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 0 6 hc356 hc357 (by decide) hok356 hok357

def hc353 : HCert := HCert.splitE 4 5 hc354 hc355
theorem hok353 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] hc353 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] 4 5 hc354 hc355 (by decide) hok354 hok355

def hc351 : HCert := HCert.splitE 4 4 hc352 hc353
theorem hok351 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc351 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 6, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 4 4 hc352 hc353 (by decide) hok352 hok353

def hc349 : HCert := HCert.splitE 3 5 hc350 hc351
theorem hok349 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc349 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 5, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 3 5 hc350 hc351 (by decide) hok350 hok351

def hc347 : HCert := HCert.splitE 3 4 hc348 hc349
theorem hok347 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc347 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 3 4 hc348 hc349 (by decide) hok348 hok349

def hc345 : HCert := HCert.splitE 0 5 hc346 hc347
theorem hok345 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc345 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 0 5 hc346 hc347 (by decide) hok346 hok347

def hc343 : HCert := HCert.splitE 0 4 hc344 hc345
theorem hok343 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] hc343 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 0 4 hc344 hc345 (by decide) hok344 hok345

def hc341 : HCert := HCert.splitE 4 3 hc342 hc343
theorem hok341 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] hc341 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] 4 3 hc342 hc343 (by decide) hok342 hok343

def hc339 : HCert := HCert.splitE 4 2 hc340 hc341
theorem hok339 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc339 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 4, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 4 2 hc340 hc341 (by decide) hok340 hok341

def hc337 : HCert := HCert.splitE 3 3 hc338 hc339
theorem hok337 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc337 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 3, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 3 3 hc338 hc339 (by decide) hok338 hok339

def hc335 : HCert := HCert.splitE 3 2 hc336 hc337
theorem hok335 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc335 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 3 2 hc336 hc337 (by decide) hok336 hok337

def hc333 : HCert := HCert.splitE 0 3 hc334 hc335
theorem hok333 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc333 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 0 3 hc334 hc335 (by decide) hok334 hok335

def hc331 : HCert := HCert.splitE 0 2 hc332 hc333
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc331 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 0 2 hc332 hc333 (by decide) hok332 hok333

def hc330 : HCert := HCert.splitE 2 1 hc331 hc408
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc330 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 2 1 hc331 hc408 (by decide) hok331 hok408

def hc329 : HCert := HCert.splitE 1 1 hc330 hc409
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] hc329 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 1 1 hc330 hc409 (by decide) hok330 hok409

def hc327 : HCert := HCert.splitE 4 1 hc328 hc329
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] hc327 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] 4 1 hc328 hc329 (by decide) hok328 hok329

def hc325 : HCert := HCert.splitE 3 1 hc326 hc327
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] hc325 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] 3 1 hc326 hc327 (by decide) hok326 hok327

def hc323 : HCert := HCert.splitE 0 1 hc324 hc325
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] hc323 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] 0 1 hc324 hc325 (by decide) hok324 hok325

def hc321 : HCert := HCert.splitP 5 275 hc322 hc323
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] hc321 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] 5 275 hc322 hc323 (by decide) hok322 hok323

def hc320 : HCert := HCert.tight 4 hc321
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨24, none, 1, none⟩] hc320 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨24, none, 1, none⟩] 4 hc321 (by decide) hok321

def hc852 : HCert := HCert.tight 4 hc853
theorem hok852 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨24, none, 1, none⟩] hc852 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 hc853 (by decide) hok853

def hc850 : HCert := HCert.splitP 4 999 hc851 hc852
theorem hok850 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨997, none, 1, none⟩, ⟨24, none, 1, none⟩] hc850 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨997, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 999 hc851 hc852 (by decide) hok851 hok852

def hc848 : HCert := HCert.splitP 4 996 hc849 hc850
theorem hok848 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨996, none, 1, none⟩, ⟨24, none, 1, none⟩] hc848 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨996, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 996 hc849 hc850 (by decide) hok849 hok850

def hc846 : HCert := HCert.splitP 4 995 hc847 hc848
theorem hok846 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨991, none, 1, none⟩, ⟨24, none, 1, none⟩] hc846 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨991, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 995 hc847 hc848 (by decide) hok847 hok848

def hc844 : HCert := HCert.splitP 4 990 hc845 hc846
theorem hok844 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨990, none, 1, none⟩, ⟨24, none, 1, none⟩] hc844 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨990, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 990 hc845 hc846 (by decide) hok845 hok846

def hc842 : HCert := HCert.splitP 4 989 hc843 hc844
theorem hok842 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨983, none, 1, none⟩, ⟨24, none, 1, none⟩] hc842 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨983, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 989 hc843 hc844 (by decide) hok843 hok844

def hc840 : HCert := HCert.splitP 4 982 hc841 hc842
theorem hok840 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨982, none, 1, none⟩, ⟨24, none, 1, none⟩] hc840 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨982, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 982 hc841 hc842 (by decide) hok841 hok842

def hc838 : HCert := HCert.splitP 4 981 hc839 hc840
theorem hok838 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨977, none, 1, none⟩, ⟨24, none, 1, none⟩] hc838 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨977, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 981 hc839 hc840 (by decide) hok839 hok840

def hc836 : HCert := HCert.splitP 4 976 hc837 hc838
theorem hok836 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨976, none, 1, none⟩, ⟨24, none, 1, none⟩] hc836 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨976, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 976 hc837 hc838 (by decide) hok837 hok838

def hc834 : HCert := HCert.splitP 4 975 hc835 hc836
theorem hok834 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨971, none, 1, none⟩, ⟨24, none, 1, none⟩] hc834 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨971, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 975 hc835 hc836 (by decide) hok835 hok836

def hc832 : HCert := HCert.splitP 4 970 hc833 hc834
theorem hok832 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨970, none, 1, none⟩, ⟨24, none, 1, none⟩] hc832 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨970, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 970 hc833 hc834 (by decide) hok833 hok834

def hc830 : HCert := HCert.splitP 4 969 hc831 hc832
theorem hok830 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨967, none, 1, none⟩, ⟨24, none, 1, none⟩] hc830 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨967, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 969 hc831 hc832 (by decide) hok831 hok832

def hc828 : HCert := HCert.splitP 4 966 hc829 hc830
theorem hok828 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨966, none, 1, none⟩, ⟨24, none, 1, none⟩] hc828 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨966, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 966 hc829 hc830 (by decide) hok829 hok830

def hc826 : HCert := HCert.splitP 4 965 hc827 hc828
theorem hok826 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨953, none, 1, none⟩, ⟨24, none, 1, none⟩] hc826 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨953, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 965 hc827 hc828 (by decide) hok827 hok828

def hc824 : HCert := HCert.splitP 4 952 hc825 hc826
theorem hok824 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨952, none, 1, none⟩, ⟨24, none, 1, none⟩] hc824 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨952, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 952 hc825 hc826 (by decide) hok825 hok826

def hc822 : HCert := HCert.splitP 4 951 hc823 hc824
theorem hok822 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨947, none, 1, none⟩, ⟨24, none, 1, none⟩] hc822 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨947, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 951 hc823 hc824 (by decide) hok823 hok824

def hc820 : HCert := HCert.splitP 4 946 hc821 hc822
theorem hok820 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨946, none, 1, none⟩, ⟨24, none, 1, none⟩] hc820 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨946, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 946 hc821 hc822 (by decide) hok821 hok822

def hc818 : HCert := HCert.splitP 4 945 hc819 hc820
theorem hok818 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨941, none, 1, none⟩, ⟨24, none, 1, none⟩] hc818 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨941, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 945 hc819 hc820 (by decide) hok819 hok820

def hc816 : HCert := HCert.splitP 4 940 hc817 hc818
theorem hok816 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨940, none, 1, none⟩, ⟨24, none, 1, none⟩] hc816 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨940, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 940 hc817 hc818 (by decide) hok817 hok818

def hc814 : HCert := HCert.splitP 4 939 hc815 hc816
theorem hok814 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨937, none, 1, none⟩, ⟨24, none, 1, none⟩] hc814 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨937, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 939 hc815 hc816 (by decide) hok815 hok816

def hc812 : HCert := HCert.splitP 4 936 hc813 hc814
theorem hok812 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨936, none, 1, none⟩, ⟨24, none, 1, none⟩] hc812 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨936, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 936 hc813 hc814 (by decide) hok813 hok814

def hc810 : HCert := HCert.splitP 4 935 hc811 hc812
theorem hok810 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨929, none, 1, none⟩, ⟨24, none, 1, none⟩] hc810 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨929, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 935 hc811 hc812 (by decide) hok811 hok812

def hc808 : HCert := HCert.splitP 4 928 hc809 hc810
theorem hok808 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨928, none, 1, none⟩, ⟨24, none, 1, none⟩] hc808 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨928, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 928 hc809 hc810 (by decide) hok809 hok810

def hc806 : HCert := HCert.splitP 4 927 hc807 hc808
theorem hok806 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨919, none, 1, none⟩, ⟨24, none, 1, none⟩] hc806 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨919, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 927 hc807 hc808 (by decide) hok807 hok808

def hc804 : HCert := HCert.splitP 4 918 hc805 hc806
theorem hok804 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨918, none, 1, none⟩, ⟨24, none, 1, none⟩] hc804 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨918, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 918 hc805 hc806 (by decide) hok805 hok806

def hc802 : HCert := HCert.splitP 4 917 hc803 hc804
theorem hok802 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨911, none, 1, none⟩, ⟨24, none, 1, none⟩] hc802 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨911, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 917 hc803 hc804 (by decide) hok803 hok804

def hc800 : HCert := HCert.splitP 4 910 hc801 hc802
theorem hok800 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨910, none, 1, none⟩, ⟨24, none, 1, none⟩] hc800 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨910, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 910 hc801 hc802 (by decide) hok801 hok802

def hc798 : HCert := HCert.splitP 4 909 hc799 hc800
theorem hok798 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨907, none, 1, none⟩, ⟨24, none, 1, none⟩] hc798 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨907, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 909 hc799 hc800 (by decide) hok799 hok800

def hc796 : HCert := HCert.splitP 4 906 hc797 hc798
theorem hok796 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨906, none, 1, none⟩, ⟨24, none, 1, none⟩] hc796 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨906, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 906 hc797 hc798 (by decide) hok797 hok798

def hc794 : HCert := HCert.splitP 4 905 hc795 hc796
theorem hok794 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨887, none, 1, none⟩, ⟨24, none, 1, none⟩] hc794 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨887, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 905 hc795 hc796 (by decide) hok795 hok796

def hc792 : HCert := HCert.splitP 4 886 hc793 hc794
theorem hok792 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨886, none, 1, none⟩, ⟨24, none, 1, none⟩] hc792 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨886, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 886 hc793 hc794 (by decide) hok793 hok794

def hc790 : HCert := HCert.splitP 4 885 hc791 hc792
theorem hok790 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨883, none, 1, none⟩, ⟨24, none, 1, none⟩] hc790 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨883, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 885 hc791 hc792 (by decide) hok791 hok792

def hc788 : HCert := HCert.splitP 4 882 hc789 hc790
theorem hok788 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨882, none, 1, none⟩, ⟨24, none, 1, none⟩] hc788 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨882, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 882 hc789 hc790 (by decide) hok789 hok790

def hc786 : HCert := HCert.splitP 4 881 hc787 hc788
theorem hok786 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨881, none, 1, none⟩, ⟨24, none, 1, none⟩] hc786 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨881, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 881 hc787 hc788 (by decide) hok787 hok788

def hc784 : HCert := HCert.splitP 4 880 hc785 hc786
theorem hok784 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨880, none, 1, none⟩, ⟨24, none, 1, none⟩] hc784 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨880, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 880 hc785 hc786 (by decide) hok785 hok786

def hc782 : HCert := HCert.splitP 4 879 hc783 hc784
theorem hok782 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨877, none, 1, none⟩, ⟨24, none, 1, none⟩] hc782 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨877, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 879 hc783 hc784 (by decide) hok783 hok784

def hc780 : HCert := HCert.splitP 4 876 hc781 hc782
theorem hok780 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨876, none, 1, none⟩, ⟨24, none, 1, none⟩] hc780 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨876, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 876 hc781 hc782 (by decide) hok781 hok782

def hc778 : HCert := HCert.splitP 4 875 hc779 hc780
theorem hok778 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨863, none, 1, none⟩, ⟨24, none, 1, none⟩] hc778 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨863, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 875 hc779 hc780 (by decide) hok779 hok780

def hc776 : HCert := HCert.splitP 4 862 hc777 hc778
theorem hok776 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨862, none, 1, none⟩, ⟨24, none, 1, none⟩] hc776 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨862, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 862 hc777 hc778 (by decide) hok777 hok778

def hc774 : HCert := HCert.splitP 4 861 hc775 hc776
theorem hok774 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨859, none, 1, none⟩, ⟨24, none, 1, none⟩] hc774 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨859, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 861 hc775 hc776 (by decide) hok775 hok776

def hc772 : HCert := HCert.splitP 4 858 hc773 hc774
theorem hok772 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨858, none, 1, none⟩, ⟨24, none, 1, none⟩] hc772 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨858, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 858 hc773 hc774 (by decide) hok773 hok774

def hc770 : HCert := HCert.splitP 4 857 hc771 hc772
theorem hok770 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨857, none, 1, none⟩, ⟨24, none, 1, none⟩] hc770 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨857, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 857 hc771 hc772 (by decide) hok771 hok772

def hc768 : HCert := HCert.splitP 4 856 hc769 hc770
theorem hok768 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨856, none, 1, none⟩, ⟨24, none, 1, none⟩] hc768 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨856, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 856 hc769 hc770 (by decide) hok769 hok770

def hc766 : HCert := HCert.splitP 4 855 hc767 hc768
theorem hok766 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨853, none, 1, none⟩, ⟨24, none, 1, none⟩] hc766 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨853, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 855 hc767 hc768 (by decide) hok767 hok768

def hc764 : HCert := HCert.splitP 4 852 hc765 hc766
theorem hok764 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨852, none, 1, none⟩, ⟨24, none, 1, none⟩] hc764 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨852, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 852 hc765 hc766 (by decide) hok765 hok766

def hc762 : HCert := HCert.splitP 4 851 hc763 hc764
theorem hok762 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨839, none, 1, none⟩, ⟨24, none, 1, none⟩] hc762 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨839, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 851 hc763 hc764 (by decide) hok763 hok764

def hc760 : HCert := HCert.splitP 4 838 hc761 hc762
theorem hok760 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨838, none, 1, none⟩, ⟨24, none, 1, none⟩] hc760 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨838, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 838 hc761 hc762 (by decide) hok761 hok762

def hc758 : HCert := HCert.splitP 4 837 hc759 hc760
theorem hok758 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨829, none, 1, none⟩, ⟨24, none, 1, none⟩] hc758 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨829, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 837 hc759 hc760 (by decide) hok759 hok760

def hc756 : HCert := HCert.splitP 4 828 hc757 hc758
theorem hok756 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨828, none, 1, none⟩, ⟨24, none, 1, none⟩] hc756 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨828, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 828 hc757 hc758 (by decide) hok757 hok758

def hc754 : HCert := HCert.splitP 4 827 hc755 hc756
theorem hok754 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨827, none, 1, none⟩, ⟨24, none, 1, none⟩] hc754 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨827, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 827 hc755 hc756 (by decide) hok755 hok756

def hc752 : HCert := HCert.splitP 4 826 hc753 hc754
theorem hok752 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨826, none, 1, none⟩, ⟨24, none, 1, none⟩] hc752 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨826, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 826 hc753 hc754 (by decide) hok753 hok754

def hc750 : HCert := HCert.splitP 4 825 hc751 hc752
theorem hok750 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨823, none, 1, none⟩, ⟨24, none, 1, none⟩] hc750 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨823, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 825 hc751 hc752 (by decide) hok751 hok752

def hc748 : HCert := HCert.splitP 4 822 hc749 hc750
theorem hok748 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨822, none, 1, none⟩, ⟨24, none, 1, none⟩] hc748 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨822, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 822 hc749 hc750 (by decide) hok749 hok750

def hc746 : HCert := HCert.splitP 4 821 hc747 hc748
theorem hok746 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨821, none, 1, none⟩, ⟨24, none, 1, none⟩] hc746 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨821, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 821 hc747 hc748 (by decide) hok747 hok748

def hc744 : HCert := HCert.splitP 4 820 hc745 hc746
theorem hok744 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨820, none, 1, none⟩, ⟨24, none, 1, none⟩] hc744 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨820, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 820 hc745 hc746 (by decide) hok745 hok746

def hc742 : HCert := HCert.splitP 4 819 hc743 hc744
theorem hok742 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨811, none, 1, none⟩, ⟨24, none, 1, none⟩] hc742 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨811, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 819 hc743 hc744 (by decide) hok743 hok744

def hc740 : HCert := HCert.splitP 4 810 hc741 hc742
theorem hok740 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨810, none, 1, none⟩, ⟨24, none, 1, none⟩] hc740 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨810, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 810 hc741 hc742 (by decide) hok741 hok742

def hc738 : HCert := HCert.splitP 4 809 hc739 hc740
theorem hok738 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨809, none, 1, none⟩, ⟨24, none, 1, none⟩] hc738 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨809, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 809 hc739 hc740 (by decide) hok739 hok740

def hc736 : HCert := HCert.splitP 4 808 hc737 hc738
theorem hok736 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨808, none, 1, none⟩, ⟨24, none, 1, none⟩] hc736 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨808, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 808 hc737 hc738 (by decide) hok737 hok738

def hc734 : HCert := HCert.splitP 4 807 hc735 hc736
theorem hok734 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨797, none, 1, none⟩, ⟨24, none, 1, none⟩] hc734 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨797, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 807 hc735 hc736 (by decide) hok735 hok736

def hc732 : HCert := HCert.splitP 4 796 hc733 hc734
theorem hok732 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨796, none, 1, none⟩, ⟨24, none, 1, none⟩] hc732 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨796, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 796 hc733 hc734 (by decide) hok733 hok734

def hc730 : HCert := HCert.splitP 4 795 hc731 hc732
theorem hok730 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨787, none, 1, none⟩, ⟨24, none, 1, none⟩] hc730 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨787, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 795 hc731 hc732 (by decide) hok731 hok732

def hc728 : HCert := HCert.splitP 4 786 hc729 hc730
theorem hok728 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨786, none, 1, none⟩, ⟨24, none, 1, none⟩] hc728 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨786, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 786 hc729 hc730 (by decide) hok729 hok730

def hc726 : HCert := HCert.splitP 4 785 hc727 hc728
theorem hok726 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨773, none, 1, none⟩, ⟨24, none, 1, none⟩] hc726 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨773, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 785 hc727 hc728 (by decide) hok727 hok728

def hc724 : HCert := HCert.splitP 4 772 hc725 hc726
theorem hok724 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨772, none, 1, none⟩, ⟨24, none, 1, none⟩] hc724 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨772, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 772 hc725 hc726 (by decide) hok725 hok726

def hc722 : HCert := HCert.splitP 4 771 hc723 hc724
theorem hok722 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨769, none, 1, none⟩, ⟨24, none, 1, none⟩] hc722 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨769, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 771 hc723 hc724 (by decide) hok723 hok724

def hc720 : HCert := HCert.splitP 4 768 hc721 hc722
theorem hok720 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨768, none, 1, none⟩, ⟨24, none, 1, none⟩] hc720 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨768, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 768 hc721 hc722 (by decide) hok721 hok722

def hc718 : HCert := HCert.splitP 4 767 hc719 hc720
theorem hok718 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨761, none, 1, none⟩, ⟨24, none, 1, none⟩] hc718 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨761, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 767 hc719 hc720 (by decide) hok719 hok720

def hc716 : HCert := HCert.splitP 4 760 hc717 hc718
theorem hok716 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨760, none, 1, none⟩, ⟨24, none, 1, none⟩] hc716 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨760, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 760 hc717 hc718 (by decide) hok717 hok718

def hc714 : HCert := HCert.splitP 4 759 hc715 hc716
theorem hok714 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨757, none, 1, none⟩, ⟨24, none, 1, none⟩] hc714 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨757, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 759 hc715 hc716 (by decide) hok715 hok716

def hc712 : HCert := HCert.splitP 4 756 hc713 hc714
theorem hok712 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨756, none, 1, none⟩, ⟨24, none, 1, none⟩] hc712 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨756, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 756 hc713 hc714 (by decide) hok713 hok714

def hc710 : HCert := HCert.splitP 4 755 hc711 hc712
theorem hok710 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨751, none, 1, none⟩, ⟨24, none, 1, none⟩] hc710 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨751, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 755 hc711 hc712 (by decide) hok711 hok712

def hc708 : HCert := HCert.splitP 4 750 hc709 hc710
theorem hok708 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨750, none, 1, none⟩, ⟨24, none, 1, none⟩] hc708 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨750, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 750 hc709 hc710 (by decide) hok709 hok710

def hc706 : HCert := HCert.splitP 4 749 hc707 hc708
theorem hok706 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨743, none, 1, none⟩, ⟨24, none, 1, none⟩] hc706 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨743, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 749 hc707 hc708 (by decide) hok707 hok708

def hc704 : HCert := HCert.splitP 4 742 hc705 hc706
theorem hok704 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨742, none, 1, none⟩, ⟨24, none, 1, none⟩] hc704 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨742, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 742 hc705 hc706 (by decide) hok705 hok706

def hc702 : HCert := HCert.splitP 4 741 hc703 hc704
theorem hok702 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨739, none, 1, none⟩, ⟨24, none, 1, none⟩] hc702 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨739, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 741 hc703 hc704 (by decide) hok703 hok704

def hc700 : HCert := HCert.splitP 4 738 hc701 hc702
theorem hok700 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨738, none, 1, none⟩, ⟨24, none, 1, none⟩] hc700 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨738, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 738 hc701 hc702 (by decide) hok701 hok702

def hc698 : HCert := HCert.splitP 4 737 hc699 hc700
theorem hok698 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨733, none, 1, none⟩, ⟨24, none, 1, none⟩] hc698 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨733, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 737 hc699 hc700 (by decide) hok699 hok700

def hc696 : HCert := HCert.splitP 4 732 hc697 hc698
theorem hok696 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨732, none, 1, none⟩, ⟨24, none, 1, none⟩] hc696 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨732, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 732 hc697 hc698 (by decide) hok697 hok698

def hc694 : HCert := HCert.splitP 4 731 hc695 hc696
theorem hok694 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨727, none, 1, none⟩, ⟨24, none, 1, none⟩] hc694 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨727, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 731 hc695 hc696 (by decide) hok695 hok696

def hc692 : HCert := HCert.splitP 4 726 hc693 hc694
theorem hok692 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨726, none, 1, none⟩, ⟨24, none, 1, none⟩] hc692 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨726, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 726 hc693 hc694 (by decide) hok693 hok694

def hc690 : HCert := HCert.splitP 4 725 hc691 hc692
theorem hok690 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨719, none, 1, none⟩, ⟨24, none, 1, none⟩] hc690 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨719, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 725 hc691 hc692 (by decide) hok691 hok692

def hc688 : HCert := HCert.splitP 4 718 hc689 hc690
theorem hok688 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨718, none, 1, none⟩, ⟨24, none, 1, none⟩] hc688 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨718, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 718 hc689 hc690 (by decide) hok689 hok690

def hc686 : HCert := HCert.splitP 4 717 hc687 hc688
theorem hok686 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨709, none, 1, none⟩, ⟨24, none, 1, none⟩] hc686 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨709, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 717 hc687 hc688 (by decide) hok687 hok688

def hc684 : HCert := HCert.splitP 4 708 hc685 hc686
theorem hok684 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨708, none, 1, none⟩, ⟨24, none, 1, none⟩] hc684 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨708, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 708 hc685 hc686 (by decide) hok685 hok686

def hc682 : HCert := HCert.splitP 4 707 hc683 hc684
theorem hok682 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨701, none, 1, none⟩, ⟨24, none, 1, none⟩] hc682 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨701, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 707 hc683 hc684 (by decide) hok683 hok684

def hc680 : HCert := HCert.splitP 4 700 hc681 hc682
theorem hok680 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨700, none, 1, none⟩, ⟨24, none, 1, none⟩] hc680 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨700, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 700 hc681 hc682 (by decide) hok681 hok682

def hc678 : HCert := HCert.splitP 4 699 hc679 hc680
theorem hok678 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨691, none, 1, none⟩, ⟨24, none, 1, none⟩] hc678 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨691, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 699 hc679 hc680 (by decide) hok679 hok680

def hc676 : HCert := HCert.splitP 4 690 hc677 hc678
theorem hok676 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨690, none, 1, none⟩, ⟨24, none, 1, none⟩] hc676 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨690, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 690 hc677 hc678 (by decide) hok677 hok678

def hc674 : HCert := HCert.splitP 4 689 hc675 hc676
theorem hok674 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨683, none, 1, none⟩, ⟨24, none, 1, none⟩] hc674 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨683, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 689 hc675 hc676 (by decide) hok675 hok676

def hc672 : HCert := HCert.splitP 4 682 hc673 hc674
theorem hok672 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨682, none, 1, none⟩, ⟨24, none, 1, none⟩] hc672 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨682, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 682 hc673 hc674 (by decide) hok673 hok674

def hc670 : HCert := HCert.splitP 4 681 hc671 hc672
theorem hok670 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨677, none, 1, none⟩, ⟨24, none, 1, none⟩] hc670 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨677, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 681 hc671 hc672 (by decide) hok671 hok672

def hc668 : HCert := HCert.splitP 4 676 hc669 hc670
theorem hok668 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨676, none, 1, none⟩, ⟨24, none, 1, none⟩] hc668 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨676, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 676 hc669 hc670 (by decide) hok669 hok670

def hc666 : HCert := HCert.splitP 4 675 hc667 hc668
theorem hok666 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨673, none, 1, none⟩, ⟨24, none, 1, none⟩] hc666 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨673, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 675 hc667 hc668 (by decide) hok667 hok668

def hc664 : HCert := HCert.splitP 4 672 hc665 hc666
theorem hok664 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨672, none, 1, none⟩, ⟨24, none, 1, none⟩] hc664 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨672, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 672 hc665 hc666 (by decide) hok665 hok666

def hc662 : HCert := HCert.splitP 4 671 hc663 hc664
theorem hok662 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨661, none, 1, none⟩, ⟨24, none, 1, none⟩] hc662 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨661, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 671 hc663 hc664 (by decide) hok663 hok664

def hc660 : HCert := HCert.splitP 4 660 hc661 hc662
theorem hok660 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨660, none, 1, none⟩, ⟨24, none, 1, none⟩] hc660 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨660, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 660 hc661 hc662 (by decide) hok661 hok662

def hc658 : HCert := HCert.splitP 4 659 hc659 hc660
theorem hok658 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨659, none, 1, none⟩, ⟨24, none, 1, none⟩] hc658 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨659, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 659 hc659 hc660 (by decide) hok659 hok660

def hc656 : HCert := HCert.splitP 4 658 hc657 hc658
theorem hok656 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨658, none, 1, none⟩, ⟨24, none, 1, none⟩] hc656 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨658, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 658 hc657 hc658 (by decide) hok657 hok658

def hc654 : HCert := HCert.splitP 4 657 hc655 hc656
theorem hok654 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨653, none, 1, none⟩, ⟨24, none, 1, none⟩] hc654 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨653, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 657 hc655 hc656 (by decide) hok655 hok656

def hc652 : HCert := HCert.splitP 4 652 hc653 hc654
theorem hok652 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨652, none, 1, none⟩, ⟨24, none, 1, none⟩] hc652 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨652, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 652 hc653 hc654 (by decide) hok653 hok654

def hc650 : HCert := HCert.splitP 4 651 hc651 hc652
theorem hok650 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨647, none, 1, none⟩, ⟨24, none, 1, none⟩] hc650 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨647, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 651 hc651 hc652 (by decide) hok651 hok652

def hc648 : HCert := HCert.splitP 4 646 hc649 hc650
theorem hok648 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨646, none, 1, none⟩, ⟨24, none, 1, none⟩] hc648 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨646, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 646 hc649 hc650 (by decide) hok649 hok650

def hc646 : HCert := HCert.splitP 4 645 hc647 hc648
theorem hok646 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨643, none, 1, none⟩, ⟨24, none, 1, none⟩] hc646 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨643, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 645 hc647 hc648 (by decide) hok647 hok648

def hc644 : HCert := HCert.splitP 4 642 hc645 hc646
theorem hok644 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨642, none, 1, none⟩, ⟨24, none, 1, none⟩] hc644 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨642, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 642 hc645 hc646 (by decide) hok645 hok646

def hc642 : HCert := HCert.splitP 4 641 hc643 hc644
theorem hok642 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨641, none, 1, none⟩, ⟨24, none, 1, none⟩] hc642 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨641, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 641 hc643 hc644 (by decide) hok643 hok644

def hc640 : HCert := HCert.splitP 4 640 hc641 hc642
theorem hok640 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨640, none, 1, none⟩, ⟨24, none, 1, none⟩] hc640 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨640, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 640 hc641 hc642 (by decide) hok641 hok642

def hc638 : HCert := HCert.splitP 4 639 hc639 hc640
theorem hok638 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨631, none, 1, none⟩, ⟨24, none, 1, none⟩] hc638 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨631, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 639 hc639 hc640 (by decide) hok639 hok640

def hc636 : HCert := HCert.splitP 4 630 hc637 hc638
theorem hok636 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨630, none, 1, none⟩, ⟨24, none, 1, none⟩] hc636 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨630, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 630 hc637 hc638 (by decide) hok637 hok638

def hc634 : HCert := HCert.splitP 4 629 hc635 hc636
theorem hok634 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨619, none, 1, none⟩, ⟨24, none, 1, none⟩] hc634 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨619, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 629 hc635 hc636 (by decide) hok635 hok636

def hc632 : HCert := HCert.splitP 4 618 hc633 hc634
theorem hok632 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨618, none, 1, none⟩, ⟨24, none, 1, none⟩] hc632 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨618, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 618 hc633 hc634 (by decide) hok633 hok634

def hc630 : HCert := HCert.splitP 4 617 hc631 hc632
theorem hok630 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨617, none, 1, none⟩, ⟨24, none, 1, none⟩] hc630 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨617, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 617 hc631 hc632 (by decide) hok631 hok632

def hc628 : HCert := HCert.splitP 4 616 hc629 hc630
theorem hok628 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨616, none, 1, none⟩, ⟨24, none, 1, none⟩] hc628 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨616, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 616 hc629 hc630 (by decide) hok629 hok630

def hc626 : HCert := HCert.splitP 4 615 hc627 hc628
theorem hok626 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨613, none, 1, none⟩, ⟨24, none, 1, none⟩] hc626 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨613, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 615 hc627 hc628 (by decide) hok627 hok628

def hc624 : HCert := HCert.splitP 4 612 hc625 hc626
theorem hok624 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨612, none, 1, none⟩, ⟨24, none, 1, none⟩] hc624 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨612, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 612 hc625 hc626 (by decide) hok625 hok626

def hc622 : HCert := HCert.splitP 4 611 hc623 hc624
theorem hok622 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨607, none, 1, none⟩, ⟨24, none, 1, none⟩] hc622 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨607, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 611 hc623 hc624 (by decide) hok623 hok624

def hc620 : HCert := HCert.splitP 4 606 hc621 hc622
theorem hok620 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨606, none, 1, none⟩, ⟨24, none, 1, none⟩] hc620 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨606, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 606 hc621 hc622 (by decide) hok621 hok622

def hc618 : HCert := HCert.splitP 4 605 hc619 hc620
theorem hok618 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨601, none, 1, none⟩, ⟨24, none, 1, none⟩] hc618 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨601, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 605 hc619 hc620 (by decide) hok619 hok620

def hc616 : HCert := HCert.splitP 4 600 hc617 hc618
theorem hok616 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨600, none, 1, none⟩, ⟨24, none, 1, none⟩] hc616 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨600, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 600 hc617 hc618 (by decide) hok617 hok618

def hc614 : HCert := HCert.splitP 4 599 hc615 hc616
theorem hok614 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨599, none, 1, none⟩, ⟨24, none, 1, none⟩] hc614 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨599, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 599 hc615 hc616 (by decide) hok615 hok616

def hc612 : HCert := HCert.splitP 4 598 hc613 hc614
theorem hok612 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨598, none, 1, none⟩, ⟨24, none, 1, none⟩] hc612 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨598, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 598 hc613 hc614 (by decide) hok613 hok614

def hc610 : HCert := HCert.splitP 4 597 hc611 hc612
theorem hok610 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨593, none, 1, none⟩, ⟨24, none, 1, none⟩] hc610 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨593, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 597 hc611 hc612 (by decide) hok611 hok612

def hc608 : HCert := HCert.splitP 4 592 hc609 hc610
theorem hok608 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨592, none, 1, none⟩, ⟨24, none, 1, none⟩] hc608 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨592, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 592 hc609 hc610 (by decide) hok609 hok610

def hc606 : HCert := HCert.splitP 4 591 hc607 hc608
theorem hok606 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨587, none, 1, none⟩, ⟨24, none, 1, none⟩] hc606 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨587, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 591 hc607 hc608 (by decide) hok607 hok608

def hc604 : HCert := HCert.splitP 4 586 hc605 hc606
theorem hok604 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨586, none, 1, none⟩, ⟨24, none, 1, none⟩] hc604 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨586, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 586 hc605 hc606 (by decide) hok605 hok606

def hc602 : HCert := HCert.splitP 4 585 hc603 hc604
theorem hok602 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨577, none, 1, none⟩, ⟨24, none, 1, none⟩] hc602 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨577, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 585 hc603 hc604 (by decide) hok603 hok604

def hc600 : HCert := HCert.splitP 4 576 hc601 hc602
theorem hok600 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨576, none, 1, none⟩, ⟨24, none, 1, none⟩] hc600 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨576, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 576 hc601 hc602 (by decide) hok601 hok602

def hc598 : HCert := HCert.splitP 4 575 hc599 hc600
theorem hok598 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨571, none, 1, none⟩, ⟨24, none, 1, none⟩] hc598 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨571, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 575 hc599 hc600 (by decide) hok599 hok600

def hc596 : HCert := HCert.splitP 4 570 hc597 hc598
theorem hok596 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨570, none, 1, none⟩, ⟨24, none, 1, none⟩] hc596 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨570, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 570 hc597 hc598 (by decide) hok597 hok598

def hc594 : HCert := HCert.splitP 4 569 hc595 hc596
theorem hok594 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨569, none, 1, none⟩, ⟨24, none, 1, none⟩] hc594 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨569, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 569 hc595 hc596 (by decide) hok595 hok596

def hc592 : HCert := HCert.splitP 4 568 hc593 hc594
theorem hok592 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨568, none, 1, none⟩, ⟨24, none, 1, none⟩] hc592 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨568, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 568 hc593 hc594 (by decide) hok593 hok594

def hc590 : HCert := HCert.splitP 4 567 hc591 hc592
theorem hok590 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨563, none, 1, none⟩, ⟨24, none, 1, none⟩] hc590 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨563, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 567 hc591 hc592 (by decide) hok591 hok592

def hc588 : HCert := HCert.splitP 4 562 hc589 hc590
theorem hok588 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨562, none, 1, none⟩, ⟨24, none, 1, none⟩] hc588 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨562, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 562 hc589 hc590 (by decide) hok589 hok590

def hc586 : HCert := HCert.splitP 4 561 hc587 hc588
theorem hok586 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨557, none, 1, none⟩, ⟨24, none, 1, none⟩] hc586 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨557, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 561 hc587 hc588 (by decide) hok587 hok588

def hc584 : HCert := HCert.splitP 4 556 hc585 hc586
theorem hok584 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨556, none, 1, none⟩, ⟨24, none, 1, none⟩] hc584 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨556, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 556 hc585 hc586 (by decide) hok585 hok586

def hc582 : HCert := HCert.splitP 4 555 hc583 hc584
theorem hok582 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨547, none, 1, none⟩, ⟨24, none, 1, none⟩] hc582 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨547, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 555 hc583 hc584 (by decide) hok583 hok584

def hc580 : HCert := HCert.splitP 4 546 hc581 hc582
theorem hok580 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨546, none, 1, none⟩, ⟨24, none, 1, none⟩] hc580 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨546, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 546 hc581 hc582 (by decide) hok581 hok582

def hc578 : HCert := HCert.splitP 4 545 hc579 hc580
theorem hok578 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨541, none, 1, none⟩, ⟨24, none, 1, none⟩] hc578 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨541, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 545 hc579 hc580 (by decide) hok579 hok580

def hc576 : HCert := HCert.splitP 4 540 hc577 hc578
theorem hok576 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨540, none, 1, none⟩, ⟨24, none, 1, none⟩] hc576 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨540, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 540 hc577 hc578 (by decide) hok577 hok578

def hc574 : HCert := HCert.splitP 4 539 hc575 hc576
theorem hok574 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨523, none, 1, none⟩, ⟨24, none, 1, none⟩] hc574 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨523, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 539 hc575 hc576 (by decide) hok575 hok576

def hc572 : HCert := HCert.splitP 4 522 hc573 hc574
theorem hok572 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨522, none, 1, none⟩, ⟨24, none, 1, none⟩] hc572 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨522, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 522 hc573 hc574 (by decide) hok573 hok574

def hc570 : HCert := HCert.splitP 4 521 hc571 hc572
theorem hok570 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨521, none, 1, none⟩, ⟨24, none, 1, none⟩] hc570 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨521, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 521 hc571 hc572 (by decide) hok571 hok572

def hc568 : HCert := HCert.splitP 4 520 hc569 hc570
theorem hok568 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨520, none, 1, none⟩, ⟨24, none, 1, none⟩] hc568 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨520, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 520 hc569 hc570 (by decide) hok569 hok570

def hc566 : HCert := HCert.splitP 4 519 hc567 hc568
theorem hok566 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨509, none, 1, none⟩, ⟨24, none, 1, none⟩] hc566 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨509, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 519 hc567 hc568 (by decide) hok567 hok568

def hc564 : HCert := HCert.splitP 4 508 hc565 hc566
theorem hok564 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨508, none, 1, none⟩, ⟨24, none, 1, none⟩] hc564 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨508, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 508 hc565 hc566 (by decide) hok565 hok566

def hc562 : HCert := HCert.splitP 4 507 hc563 hc564
theorem hok562 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨503, none, 1, none⟩, ⟨24, none, 1, none⟩] hc562 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨503, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 507 hc563 hc564 (by decide) hok563 hok564

def hc560 : HCert := HCert.splitP 4 502 hc561 hc562
theorem hok560 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨502, none, 1, none⟩, ⟨24, none, 1, none⟩] hc560 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨502, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 502 hc561 hc562 (by decide) hok561 hok562

def hc558 : HCert := HCert.splitP 4 501 hc559 hc560
theorem hok558 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨499, none, 1, none⟩, ⟨24, none, 1, none⟩] hc558 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨499, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 501 hc559 hc560 (by decide) hok559 hok560

def hc556 : HCert := HCert.splitP 4 498 hc557 hc558
theorem hok556 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨498, none, 1, none⟩, ⟨24, none, 1, none⟩] hc556 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨498, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 498 hc557 hc558 (by decide) hok557 hok558

def hc554 : HCert := HCert.splitP 4 497 hc555 hc556
theorem hok554 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨491, none, 1, none⟩, ⟨24, none, 1, none⟩] hc554 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨491, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 497 hc555 hc556 (by decide) hok555 hok556

def hc552 : HCert := HCert.splitP 4 490 hc553 hc554
theorem hok552 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨490, none, 1, none⟩, ⟨24, none, 1, none⟩] hc552 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨490, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 490 hc553 hc554 (by decide) hok553 hok554

def hc550 : HCert := HCert.splitP 4 489 hc551 hc552
theorem hok550 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨487, none, 1, none⟩, ⟨24, none, 1, none⟩] hc550 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨487, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 489 hc551 hc552 (by decide) hok551 hok552

def hc548 : HCert := HCert.splitP 4 486 hc549 hc550
theorem hok548 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨486, none, 1, none⟩, ⟨24, none, 1, none⟩] hc548 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨486, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 486 hc549 hc550 (by decide) hok549 hok550

def hc546 : HCert := HCert.splitP 4 485 hc547 hc548
theorem hok546 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨479, none, 1, none⟩, ⟨24, none, 1, none⟩] hc546 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨479, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 485 hc547 hc548 (by decide) hok547 hok548

def hc544 : HCert := HCert.splitP 4 478 hc545 hc546
theorem hok544 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨478, none, 1, none⟩, ⟨24, none, 1, none⟩] hc544 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨478, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 478 hc545 hc546 (by decide) hok545 hok546

def hc542 : HCert := HCert.splitP 4 477 hc543 hc544
theorem hok542 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨467, none, 1, none⟩, ⟨24, none, 1, none⟩] hc542 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨467, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 477 hc543 hc544 (by decide) hok543 hok544

def hc540 : HCert := HCert.splitP 4 466 hc541 hc542
theorem hok540 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨466, none, 1, none⟩, ⟨24, none, 1, none⟩] hc540 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨466, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 466 hc541 hc542 (by decide) hok541 hok542

def hc538 : HCert := HCert.splitP 4 465 hc539 hc540
theorem hok538 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨463, none, 1, none⟩, ⟨24, none, 1, none⟩] hc538 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨463, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 465 hc539 hc540 (by decide) hok539 hok540

def hc536 : HCert := HCert.splitP 4 462 hc537 hc538
theorem hok536 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨462, none, 1, none⟩, ⟨24, none, 1, none⟩] hc536 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨462, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 462 hc537 hc538 (by decide) hok537 hok538

def hc534 : HCert := HCert.splitP 4 461 hc535 hc536
theorem hok534 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨461, none, 1, none⟩, ⟨24, none, 1, none⟩] hc534 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨461, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 461 hc535 hc536 (by decide) hok535 hok536

def hc532 : HCert := HCert.splitP 4 460 hc533 hc534
theorem hok532 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨460, none, 1, none⟩, ⟨24, none, 1, none⟩] hc532 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨460, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 460 hc533 hc534 (by decide) hok533 hok534

def hc530 : HCert := HCert.splitP 4 459 hc531 hc532
theorem hok530 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨457, none, 1, none⟩, ⟨24, none, 1, none⟩] hc530 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨457, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 459 hc531 hc532 (by decide) hok531 hok532

def hc528 : HCert := HCert.splitP 4 456 hc529 hc530
theorem hok528 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨456, none, 1, none⟩, ⟨24, none, 1, none⟩] hc528 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨456, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 456 hc529 hc530 (by decide) hok529 hok530

def hc526 : HCert := HCert.splitP 4 455 hc527 hc528
theorem hok526 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨449, none, 1, none⟩, ⟨24, none, 1, none⟩] hc526 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨449, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 455 hc527 hc528 (by decide) hok527 hok528

def hc524 : HCert := HCert.splitP 4 448 hc525 hc526
theorem hok524 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨448, none, 1, none⟩, ⟨24, none, 1, none⟩] hc524 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨448, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 448 hc525 hc526 (by decide) hok525 hok526

def hc522 : HCert := HCert.splitP 4 447 hc523 hc524
theorem hok522 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨443, none, 1, none⟩, ⟨24, none, 1, none⟩] hc522 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨443, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 447 hc523 hc524 (by decide) hok523 hok524

def hc520 : HCert := HCert.splitP 4 442 hc521 hc522
theorem hok520 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨442, none, 1, none⟩, ⟨24, none, 1, none⟩] hc520 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨442, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 442 hc521 hc522 (by decide) hok521 hok522

def hc518 : HCert := HCert.splitP 4 441 hc519 hc520
theorem hok518 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨439, none, 1, none⟩, ⟨24, none, 1, none⟩] hc518 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨439, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 441 hc519 hc520 (by decide) hok519 hok520

def hc516 : HCert := HCert.splitP 4 438 hc517 hc518
theorem hok516 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨438, none, 1, none⟩, ⟨24, none, 1, none⟩] hc516 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨438, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 438 hc517 hc518 (by decide) hok517 hok518

def hc514 : HCert := HCert.splitP 4 437 hc515 hc516
theorem hok514 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨433, none, 1, none⟩, ⟨24, none, 1, none⟩] hc514 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨433, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 437 hc515 hc516 (by decide) hok515 hok516

def hc512 : HCert := HCert.splitP 4 432 hc513 hc514
theorem hok512 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨432, none, 1, none⟩, ⟨24, none, 1, none⟩] hc512 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨432, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 432 hc513 hc514 (by decide) hok513 hok514

def hc510 : HCert := HCert.splitP 4 431 hc511 hc512
theorem hok510 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨431, none, 1, none⟩, ⟨24, none, 1, none⟩] hc510 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨431, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 431 hc511 hc512 (by decide) hok511 hok512

def hc508 : HCert := HCert.splitP 4 430 hc509 hc510
theorem hok508 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨430, none, 1, none⟩, ⟨24, none, 1, none⟩] hc508 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨430, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 430 hc509 hc510 (by decide) hok509 hok510

def hc506 : HCert := HCert.splitP 4 429 hc507 hc508
theorem hok506 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨421, none, 1, none⟩, ⟨24, none, 1, none⟩] hc506 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨421, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 429 hc507 hc508 (by decide) hok507 hok508

def hc504 : HCert := HCert.splitP 4 420 hc505 hc506
theorem hok504 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨420, none, 1, none⟩, ⟨24, none, 1, none⟩] hc504 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨420, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 420 hc505 hc506 (by decide) hok505 hok506

def hc502 : HCert := HCert.splitP 4 419 hc503 hc504
theorem hok502 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨419, none, 1, none⟩, ⟨24, none, 1, none⟩] hc502 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨419, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 419 hc503 hc504 (by decide) hok503 hok504

def hc500 : HCert := HCert.splitP 4 418 hc501 hc502
theorem hok500 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨418, none, 1, none⟩, ⟨24, none, 1, none⟩] hc500 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨418, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 418 hc501 hc502 (by decide) hok501 hok502

def hc498 : HCert := HCert.splitP 4 417 hc499 hc500
theorem hok498 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨409, none, 1, none⟩, ⟨24, none, 1, none⟩] hc498 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨409, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 417 hc499 hc500 (by decide) hok499 hok500

def hc496 : HCert := HCert.splitP 4 408 hc497 hc498
theorem hok496 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨408, none, 1, none⟩, ⟨24, none, 1, none⟩] hc496 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨408, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 408 hc497 hc498 (by decide) hok497 hok498

def hc494 : HCert := HCert.splitP 4 407 hc495 hc496
theorem hok494 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨401, none, 1, none⟩, ⟨24, none, 1, none⟩] hc494 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨401, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 407 hc495 hc496 (by decide) hok495 hok496

def hc492 : HCert := HCert.splitP 4 400 hc493 hc494
theorem hok492 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨400, none, 1, none⟩, ⟨24, none, 1, none⟩] hc492 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨400, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 400 hc493 hc494 (by decide) hok493 hok494

def hc490 : HCert := HCert.splitP 4 399 hc491 hc492
theorem hok490 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨397, none, 1, none⟩, ⟨24, none, 1, none⟩] hc490 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨397, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 399 hc491 hc492 (by decide) hok491 hok492

def hc488 : HCert := HCert.splitP 4 396 hc489 hc490
theorem hok488 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨396, none, 1, none⟩, ⟨24, none, 1, none⟩] hc488 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨396, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 396 hc489 hc490 (by decide) hok489 hok490

def hc486 : HCert := HCert.splitP 4 395 hc487 hc488
theorem hok486 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨389, none, 1, none⟩, ⟨24, none, 1, none⟩] hc486 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨389, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 395 hc487 hc488 (by decide) hok487 hok488

def hc484 : HCert := HCert.splitP 4 388 hc485 hc486
theorem hok484 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨388, none, 1, none⟩, ⟨24, none, 1, none⟩] hc484 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨388, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 388 hc485 hc486 (by decide) hok485 hok486

def hc482 : HCert := HCert.splitP 4 387 hc483 hc484
theorem hok482 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨383, none, 1, none⟩, ⟨24, none, 1, none⟩] hc482 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨383, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 387 hc483 hc484 (by decide) hok483 hok484

def hc480 : HCert := HCert.splitP 4 382 hc481 hc482
theorem hok480 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨382, none, 1, none⟩, ⟨24, none, 1, none⟩] hc480 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨382, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 382 hc481 hc482 (by decide) hok481 hok482

def hc478 : HCert := HCert.splitP 4 381 hc479 hc480
theorem hok478 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨379, none, 1, none⟩, ⟨24, none, 1, none⟩] hc478 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨379, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 381 hc479 hc480 (by decide) hok479 hok480

def hc476 : HCert := HCert.splitP 4 378 hc477 hc478
theorem hok476 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨378, none, 1, none⟩, ⟨24, none, 1, none⟩] hc476 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨378, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 378 hc477 hc478 (by decide) hok477 hok478

def hc474 : HCert := HCert.splitP 4 377 hc475 hc476
theorem hok474 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨373, none, 1, none⟩, ⟨24, none, 1, none⟩] hc474 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨373, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 377 hc475 hc476 (by decide) hok475 hok476

def hc472 : HCert := HCert.splitP 4 372 hc473 hc474
theorem hok472 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨372, none, 1, none⟩, ⟨24, none, 1, none⟩] hc472 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨372, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 372 hc473 hc474 (by decide) hok473 hok474

def hc470 : HCert := HCert.splitP 4 371 hc471 hc472
theorem hok470 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨367, none, 1, none⟩, ⟨24, none, 1, none⟩] hc470 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨367, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 371 hc471 hc472 (by decide) hok471 hok472

def hc468 : HCert := HCert.splitP 4 366 hc469 hc470
theorem hok468 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨366, none, 1, none⟩, ⟨24, none, 1, none⟩] hc468 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨366, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 366 hc469 hc470 (by decide) hok469 hok470

def hc466 : HCert := HCert.splitP 4 365 hc467 hc468
theorem hok466 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨359, none, 1, none⟩, ⟨24, none, 1, none⟩] hc466 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨359, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 365 hc467 hc468 (by decide) hok467 hok468

def hc464 : HCert := HCert.splitP 4 358 hc465 hc466
theorem hok464 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨358, none, 1, none⟩, ⟨24, none, 1, none⟩] hc464 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨358, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 358 hc465 hc466 (by decide) hok465 hok466

def hc462 : HCert := HCert.splitP 4 357 hc463 hc464
theorem hok462 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨353, none, 1, none⟩, ⟨24, none, 1, none⟩] hc462 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨353, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 357 hc463 hc464 (by decide) hok463 hok464

def hc460 : HCert := HCert.splitP 4 352 hc461 hc462
theorem hok460 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨352, none, 1, none⟩, ⟨24, none, 1, none⟩] hc460 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨352, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 352 hc461 hc462 (by decide) hok461 hok462

def hc458 : HCert := HCert.splitP 4 351 hc459 hc460
theorem hok458 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨349, none, 1, none⟩, ⟨24, none, 1, none⟩] hc458 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨349, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 351 hc459 hc460 (by decide) hok459 hok460

def hc456 : HCert := HCert.splitP 4 348 hc457 hc458
theorem hok456 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨348, none, 1, none⟩, ⟨24, none, 1, none⟩] hc456 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨348, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 348 hc457 hc458 (by decide) hok457 hok458

def hc454 : HCert := HCert.splitP 4 347 hc455 hc456
theorem hok454 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨347, none, 1, none⟩, ⟨24, none, 1, none⟩] hc454 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨347, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 347 hc455 hc456 (by decide) hok455 hok456

def hc452 : HCert := HCert.splitP 4 346 hc453 hc454
theorem hok452 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨346, none, 1, none⟩, ⟨24, none, 1, none⟩] hc452 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨346, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 346 hc453 hc454 (by decide) hok453 hok454

def hc450 : HCert := HCert.splitP 4 345 hc451 hc452
theorem hok450 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨337, none, 1, none⟩, ⟨24, none, 1, none⟩] hc450 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨337, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 345 hc451 hc452 (by decide) hok451 hok452

def hc448 : HCert := HCert.splitP 4 336 hc449 hc450
theorem hok448 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨336, none, 1, none⟩, ⟨24, none, 1, none⟩] hc448 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨336, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 336 hc449 hc450 (by decide) hok449 hok450

def hc446 : HCert := HCert.splitP 4 335 hc447 hc448
theorem hok446 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨331, none, 1, none⟩, ⟨24, none, 1, none⟩] hc446 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨331, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 335 hc447 hc448 (by decide) hok447 hok448

def hc444 : HCert := HCert.splitP 4 330 hc445 hc446
theorem hok444 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨330, none, 1, none⟩, ⟨24, none, 1, none⟩] hc444 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨330, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 330 hc445 hc446 (by decide) hok445 hok446

def hc442 : HCert := HCert.splitP 4 329 hc443 hc444
theorem hok442 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨317, none, 1, none⟩, ⟨24, none, 1, none⟩] hc442 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨317, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 329 hc443 hc444 (by decide) hok443 hok444

def hc440 : HCert := HCert.splitP 4 316 hc441 hc442
theorem hok440 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨316, none, 1, none⟩, ⟨24, none, 1, none⟩] hc440 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨316, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 316 hc441 hc442 (by decide) hok441 hok442

def hc438 : HCert := HCert.splitP 4 315 hc439 hc440
theorem hok438 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨313, none, 1, none⟩, ⟨24, none, 1, none⟩] hc438 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨313, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 315 hc439 hc440 (by decide) hok439 hok440

def hc436 : HCert := HCert.splitP 4 312 hc437 hc438
theorem hok436 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨312, none, 1, none⟩, ⟨24, none, 1, none⟩] hc436 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨312, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 312 hc437 hc438 (by decide) hok437 hok438

def hc434 : HCert := HCert.splitP 4 311 hc435 hc436
theorem hok434 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨311, none, 1, none⟩, ⟨24, none, 1, none⟩] hc434 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨311, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 311 hc435 hc436 (by decide) hok435 hok436

def hc432 : HCert := HCert.splitP 4 310 hc433 hc434
theorem hok432 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨310, none, 1, none⟩, ⟨24, none, 1, none⟩] hc432 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨310, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 310 hc433 hc434 (by decide) hok433 hok434

def hc430 : HCert := HCert.splitP 4 309 hc431 hc432
theorem hok430 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨307, none, 1, none⟩, ⟨24, none, 1, none⟩] hc430 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨307, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 309 hc431 hc432 (by decide) hok431 hok432

def hc428 : HCert := HCert.splitP 4 306 hc429 hc430
theorem hok428 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨306, none, 1, none⟩, ⟨24, none, 1, none⟩] hc428 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨306, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 306 hc429 hc430 (by decide) hok429 hok430

def hc426 : HCert := HCert.splitP 4 305 hc427 hc428
theorem hok426 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨293, none, 1, none⟩, ⟨24, none, 1, none⟩] hc426 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨293, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 305 hc427 hc428 (by decide) hok427 hok428

def hc424 : HCert := HCert.splitP 4 292 hc425 hc426
theorem hok424 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨292, none, 1, none⟩, ⟨24, none, 1, none⟩] hc424 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨292, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 292 hc425 hc426 (by decide) hok425 hok426

def hc422 : HCert := HCert.splitP 4 291 hc423 hc424
theorem hok422 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨283, none, 1, none⟩, ⟨24, none, 1, none⟩] hc422 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨283, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 291 hc423 hc424 (by decide) hok423 hok424

def hc420 : HCert := HCert.splitP 4 282 hc421 hc422
theorem hok420 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨282, none, 1, none⟩, ⟨24, none, 1, none⟩] hc420 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨282, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 282 hc421 hc422 (by decide) hok421 hok422

def hc418 : HCert := HCert.splitP 4 281 hc419 hc420
theorem hok418 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨281, none, 1, none⟩, ⟨24, none, 1, none⟩] hc418 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨281, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 281 hc419 hc420 (by decide) hok419 hok420

def hc416 : HCert := HCert.splitP 4 280 hc417 hc418
theorem hok416 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨280, none, 1, none⟩, ⟨24, none, 1, none⟩] hc416 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨280, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 280 hc417 hc418 (by decide) hok417 hok418

def hc414 : HCert := HCert.splitP 4 279 hc415 hc416
theorem hok414 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨277, none, 1, none⟩, ⟨24, none, 1, none⟩] hc414 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨277, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 279 hc415 hc416 (by decide) hok415 hok416

def hc412 : HCert := HCert.splitP 4 276 hc413 hc414
theorem hok412 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨276, none, 1, none⟩, ⟨24, none, 1, none⟩] hc412 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨276, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 276 hc413 hc414 (by decide) hok413 hok414

def hc410 : HCert := HCert.splitP 4 275 hc411 hc412
theorem hok410 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨271, none, 1, none⟩, ⟨24, none, 1, none⟩] hc410 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨271, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 275 hc411 hc412 (by decide) hok411 hok412

def hc319 : HCert := HCert.splitP 4 270 hc320 hc410
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, none, 1, none⟩, ⟨24, none, 1, none⟩] hc319 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨270, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 270 hc320 hc410 (by decide) hok320 hok410

def hc317 : HCert := HCert.splitP 4 269 hc318 hc319
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨269, none, 1, none⟩, ⟨24, none, 1, none⟩] hc317 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨269, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 269 hc318 hc319 (by decide) hok318 hok319

def hc190 : HCert := HCert.splitP 4 268 hc191 hc317
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, none, 1, none⟩, ⟨24, none, 1, none⟩] hc190 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨268, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 268 hc191 hc317 (by decide) hok191 hok317

def hc188 : HCert := HCert.splitP 4 267 hc189 hc190
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨263, none, 1, none⟩, ⟨24, none, 1, none⟩] hc188 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨263, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 267 hc189 hc190 (by decide) hok189 hok190

def hc186 : HCert := HCert.splitP 4 262 hc187 hc188
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨262, none, 1, none⟩, ⟨24, none, 1, none⟩] hc186 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨262, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 262 hc187 hc188 (by decide) hok187 hok188

def hc184 : HCert := HCert.splitP 4 261 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨257, none, 1, none⟩, ⟨24, none, 1, none⟩] hc184 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨257, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 261 hc185 hc186 (by decide) hok185 hok186

def hc182 : HCert := HCert.splitP 4 256 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨256, none, 1, none⟩, ⟨24, none, 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨256, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 256 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitP 4 255 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨251, none, 1, none⟩, ⟨24, none, 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨251, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 255 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 4 250 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨250, none, 1, none⟩, ⟨24, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨250, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 250 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 4 249 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨241, none, 1, none⟩, ⟨24, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨241, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 249 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitP 4 240 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨240, none, 1, none⟩, ⟨24, none, 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨240, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 240 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitP 4 239 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨239, none, 1, none⟩, ⟨24, none, 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨239, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 239 hc173 hc174 (by decide) hok173 hok174

def hc170 : HCert := HCert.splitP 4 238 hc171 hc172
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨238, none, 1, none⟩, ⟨24, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨238, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 238 hc171 hc172 (by decide) hok171 hok172

def hc168 : HCert := HCert.splitP 4 237 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨233, none, 1, none⟩, ⟨24, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨233, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 237 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 4 232 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨232, none, 1, none⟩, ⟨24, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨232, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 232 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitP 4 231 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨229, none, 1, none⟩, ⟨24, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨229, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 231 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitP 4 228 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨228, none, 1, none⟩, ⟨24, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨228, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 228 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 4 227 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨227, none, 1, none⟩, ⟨24, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨227, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 227 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 4 226 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨226, none, 1, none⟩, ⟨24, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨226, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 226 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 4 225 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨223, none, 1, none⟩, ⟨24, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨223, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 225 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 4 222 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨222, none, 1, none⟩, ⟨24, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨222, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 222 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 4 221 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨211, none, 1, none⟩, ⟨24, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨211, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 221 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 4 210 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨210, none, 1, none⟩, ⟨24, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨210, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 210 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 4 209 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨199, none, 1, none⟩, ⟨24, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨199, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 209 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 4 198 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨198, none, 1, none⟩, ⟨24, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨198, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 198 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 4 197 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨197, none, 1, none⟩, ⟨24, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨197, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 197 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 4 196 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨196, none, 1, none⟩, ⟨24, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨196, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 196 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 4 195 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨193, none, 1, none⟩, ⟨24, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨193, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 195 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 192 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨192, none, 1, none⟩, ⟨24, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨192, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 192 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 191 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨191, none, 1, none⟩, ⟨24, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨191, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 191 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 190 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨190, none, 1, none⟩, ⟨24, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨190, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 190 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 189 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨181, none, 1, none⟩, ⟨24, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨181, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 189 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 180 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨180, none, 1, none⟩, ⟨24, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨180, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 180 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 179 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨179, none, 1, none⟩, ⟨24, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨179, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 179 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 178 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨178, none, 1, none⟩, ⟨24, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨178, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 178 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 177 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨173, none, 1, none⟩, ⟨24, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨173, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 177 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 172 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨172, none, 1, none⟩, ⟨24, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨172, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 172 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 171 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨167, none, 1, none⟩, ⟨24, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨167, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 171 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 166 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨166, none, 1, none⟩, ⟨24, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨166, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 166 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 165 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨163, none, 1, none⟩, ⟨24, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨163, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 165 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 162 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨162, none, 1, none⟩, ⟨24, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨162, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 162 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 161 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨157, none, 1, none⟩, ⟨24, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨157, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 161 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 156 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨156, none, 1, none⟩, ⟨24, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨156, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 156 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 155 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨151, none, 1, none⟩, ⟨24, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨151, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 155 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 150 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨150, none, 1, none⟩, ⟨24, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨150, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 150 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 149 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨149, none, 1, none⟩, ⟨24, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨149, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 149 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 148 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨148, none, 1, none⟩, ⟨24, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨148, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 148 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 147 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨139, none, 1, none⟩, ⟨24, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨139, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 147 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 138 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨138, none, 1, none⟩, ⟨24, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨138, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 138 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 137 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨137, none, 1, none⟩, ⟨24, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨137, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 137 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 136 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨136, none, 1, none⟩, ⟨24, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨136, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 136 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 135 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨131, none, 1, none⟩, ⟨24, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨131, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 135 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 130 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨130, none, 1, none⟩, ⟨24, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨130, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 130 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 129 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨127, none, 1, none⟩, ⟨24, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨127, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 129 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 126 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨126, none, 1, none⟩, ⟨24, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨126, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 126 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 125 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨113, none, 1, none⟩, ⟨24, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨113, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 125 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 112 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨112, none, 1, none⟩, ⟨24, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨112, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 112 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 111 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨109, none, 1, none⟩, ⟨24, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨109, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 111 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 108 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨108, none, 1, none⟩, ⟨24, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨108, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 108 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 107 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨107, none, 1, none⟩, ⟨24, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨107, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 107 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 106 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨106, none, 1, none⟩, ⟨24, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨106, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 106 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 105 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨103, none, 1, none⟩, ⟨24, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨103, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 105 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 102 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨102, none, 1, none⟩, ⟨24, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨102, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 102 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 101 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨101, none, 1, none⟩, ⟨24, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨101, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 101 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 100 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨100, none, 1, none⟩, ⟨24, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨100, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 100 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 99 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨97, none, 1, none⟩, ⟨24, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨97, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 99 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 96 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, none, 1, none⟩, ⟨24, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 96 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 95 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, none, 1, none⟩, ⟨24, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 95 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 88 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, none, 1, none⟩, ⟨24, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 88 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 87 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, none, 1, none⟩, ⟨24, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 87 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 82 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, none, 1, none⟩, ⟨24, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 82 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 81 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, none, 1, none⟩, ⟨24, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 81 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 78 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, none, 1, none⟩, ⟨24, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 78 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 77 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, none, 1, none⟩, ⟨24, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 77 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 72 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, none, 1, none⟩, ⟨24, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 72 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 71 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, none, 1, none⟩, ⟨24, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 71 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 70 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, none, 1, none⟩, ⟨24, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 70 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 69 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, none, 1, none⟩, ⟨24, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 69 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 66 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, none, 1, none⟩, ⟨24, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 66 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 65 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, none, 1, none⟩, ⟨24, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 65 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 60 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, none, 1, none⟩, ⟨24, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 60 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 59 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, none, 1, none⟩, ⟨24, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 59 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 58 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, none, 1, none⟩, ⟨24, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 58 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 57 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, none, 1, none⟩, ⟨24, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 57 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 52 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, none, 1, none⟩, ⟨24, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 52 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 51 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, none, 1, none⟩, ⟨24, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 51 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 46 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, none, 1, none⟩, ⟨24, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 46 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 45 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, none, 1, none⟩, ⟨24, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 45 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 42 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, none, 1, none⟩, ⟨24, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 42 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 41 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, none, 1, none⟩, ⟨24, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 41 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 40 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, none, 1, none⟩, ⟨24, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 40 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 39 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, none, 1, none⟩, ⟨24, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 39 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 36 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, none, 1, none⟩, ⟨24, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 36 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 35 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, none, 1, none⟩, ⟨24, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 35 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 30 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, none, 1, none⟩, ⟨24, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 30 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 29 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, none, 1, none⟩, ⟨24, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 29 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 28 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 28 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 27 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 27 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R25Box

#print axioms LibAOmega6Q5R25Box.cert_ok
