/-
  lib/AOmega6Q5R63Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R63 above the chunks (66 inner nodes, 0 holes, 66 chunks in 6 modules, 110785 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R63C00
import lib.AOmega6Q5R63C01
import lib.AOmega6Q5R63C02
import lib.AOmega6Q5R63C03
import lib.AOmega6Q5R63C04
import lib.AOmega6Q5R63C05

set_option maxRecDepth 100000

namespace LibAOmega6Q5R63Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R63C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨90, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R63C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R63C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨90, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R63C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R63C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨90, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R63C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R63C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨90, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R63C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R63C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨90, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R63C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R63C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨90, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R63C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R63C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨90, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R63C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R63C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨90, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R63C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R63C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨90, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R63C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R63C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨90, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R63C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R63C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨90, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R63C00.ok21

def hc25 : HCert := HCert.base LibAOmega6Q5R63C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, (some 125), 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R63C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R63C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R63C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R63C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R63C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R63C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R63C00.ok31

def hc34 : HCert := HCert.base LibAOmega6Q5R63C00.c34
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 1, (some 1)⟩, ⟨126, none, 1, none⟩] hc34 = true := base_okH LibAOmega6Q5R63C00.ok34

def hc36 : HCert := HCert.base LibAOmega6Q5R63C00.c36
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc36 = true := base_okH LibAOmega6Q5R63C00.ok36

def hc38 : HCert := HCert.base LibAOmega6Q5R63C00.c38
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc38 = true := base_okH LibAOmega6Q5R63C00.ok38

def hc40 : HCert := HCert.base LibAOmega6Q5R63C00.c40
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc40 = true := base_okH LibAOmega6Q5R63C00.ok40

def hc42 : HCert := HCert.base LibAOmega6Q5R63C00.c42
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc42 = true := base_okH LibAOmega6Q5R63C00.ok42

def hc44 : HCert := HCert.base LibAOmega6Q5R63C00.c44
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc44 = true := base_okH LibAOmega6Q5R63C00.ok44

def hc46 : HCert := HCert.base LibAOmega6Q5R63C00.c46
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc46 = true := base_okH LibAOmega6Q5R63C00.ok46

def hc48 : HCert := HCert.base LibAOmega6Q5R63C00.c48
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, (some 2)⟩, ⟨126, none, 1, none⟩] hc48 = true := base_okH LibAOmega6Q5R63C00.ok48

def hc50 : HCert := HCert.base LibAOmega6Q5R63C00.c50
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 3, (some 3)⟩, ⟨126, none, 1, none⟩] hc50 = true := base_okH LibAOmega6Q5R63C00.ok50

def hc52 : HCert := HCert.base LibAOmega6Q5R63C00.c52
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q5R63C00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q5R63C00.c54
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q5R63C00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q5R63C00.c56
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q5R63C00.ok56

def hc58 : HCert := HCert.base LibAOmega6Q5R63C00.c58
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc58 = true := base_okH LibAOmega6Q5R63C00.ok58

def hc60 : HCert := HCert.base LibAOmega6Q5R63C00.c60
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc60 = true := base_okH LibAOmega6Q5R63C00.ok60

def hc62 : HCert := HCert.base LibAOmega6Q5R63C00.c62
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, (some 4)⟩, ⟨126, none, 1, none⟩] hc62 = true := base_okH LibAOmega6Q5R63C00.ok62

def hc64 : HCert := HCert.base LibAOmega6Q5R63C00.c64
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, none⟩, ⟨126, none, 1, none⟩] hc64 = true := base_okH LibAOmega6Q5R63C00.ok64

def hc66 : HCert := HCert.base LibAOmega6Q5R63C00.c66
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, (some 5)⟩, ⟨126, none, 1, none⟩] hc66 = true := base_okH LibAOmega6Q5R63C00.ok66

def hc68 : HCert := HCert.base LibAOmega6Q5R63C00.c68
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc68 = true := base_okH LibAOmega6Q5R63C00.ok68

def hc70 : HCert := HCert.base LibAOmega6Q5R63C00.c70
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc70 = true := base_okH LibAOmega6Q5R63C00.ok70

def hc72 : HCert := HCert.base LibAOmega6Q5R63C00.c72
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc72 = true := base_okH LibAOmega6Q5R63C00.ok72

def hc74 : HCert := HCert.base LibAOmega6Q5R63C00.c74
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc74 = true := base_okH LibAOmega6Q5R63C00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q5R63C00.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R63C00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R63C00.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R63C00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R63C00.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, (some 6)⟩, ⟨126, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R63C00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R63C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 7, (some 7)⟩, ⟨126, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R63C00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R63C00.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨126, (some 253), 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R63C00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R63C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨254, (some 255), 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R63C00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R63C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨256, (some 513), 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R63C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R63C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨514, (some 519), 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R63C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R63C00.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨520, (some 1041), 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R63C00.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R63C00.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1042, (some 1047), 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R63C00.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R63C00.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1048, (some 2097), 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R63C00.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R63C00.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨2098, (some 4197), 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R63C00.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R63C00.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4198, (some 4199), 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R63C00.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R63C00.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4200, (some 8401), 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R63C00.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R63C00.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8402, (some 8417), 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R63C00.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R63C00.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8418, (some 16837), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R63C00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R63C00.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16838, (some 16841), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R63C00.ok108

def hc112 : HCert := HCert.base LibAOmega6Q5R63C01.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, (some 25260), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R63C01.ok112

def hc113 : HCert := HCert.base LibAOmega6Q5R63C02.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨25261, (some 33678), 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R63C02.ok113

def hc114 : HCert := HCert.base LibAOmega6Q5R63C02.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33679, (some 33685), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R63C02.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R63C02.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33686, (some 33701), 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R63C02.ok116

def hc123 : HCert := HCert.base LibAOmega6Q5R63C03.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 37901), 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R63C03.ok123

def hc124 : HCert := HCert.base LibAOmega6Q5R63C04.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨37902, (some 42100), 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R63C04.ok124

def hc125 : HCert := HCert.base LibAOmega6Q5R63C04.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨42101, (some 42126), 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R63C04.ok125

def hc126 : HCert := HCert.base LibAOmega6Q5R63C04.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨42127, (some 50550), 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R63C04.ok126

def hc127 : HCert := HCert.base LibAOmega6Q5R63C04.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨50551, (some 67398), 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R63C04.ok127

def hc128 : HCert := HCert.base LibAOmega6Q5R63C04.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨67399, (some 67405), 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R63C04.ok128

def hc129 : HCert := HCert.base LibAOmega6Q5R63C04.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨67406, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R63C04.ok129

def hc130 : HCert := HCert.base LibAOmega6Q5R63C04.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 2, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R63C04.ok130

def hc131 : HCert := HCert.base LibAOmega6Q5R63C05.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨113, none, 1, none⟩, ⟨90, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R63C05.ok131

def hc111 : HCert := HCert.splitP 5 25260 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, (some 33678), 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, (some 33678), 1, none⟩] 5 25260 hc112 hc113 (by decide) hok112 hok113

def hc110 : HCert := HCert.splitP 5 33678 hc111 hc114
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, (some 33685), 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, (some 33685), 1, none⟩] 5 33678 hc111 hc114 (by decide) hok111 hok114

def hc122 : HCert := HCert.splitP 5 37901 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 42100), 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 42100), 1, none⟩] 5 37901 hc123 hc124 (by decide) hok123 hok124

def hc121 : HCert := HCert.splitP 5 42100 hc122 hc125
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 42126), 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 42126), 1, none⟩] 5 42100 hc122 hc125 (by decide) hok122 hok125

def hc120 : HCert := HCert.splitP 5 42126 hc121 hc126
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 50550), 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 50550), 1, none⟩] 5 42126 hc121 hc126 (by decide) hok121 hok126

def hc119 : HCert := HCert.splitP 5 50550 hc120 hc127
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 67398), 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 67398), 1, none⟩] 5 50550 hc120 hc127 (by decide) hok120 hok127

def hc118 : HCert := HCert.splitP 5 67398 hc119 hc128
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 67405), 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, (some 67405), 1, none⟩] 5 67398 hc119 hc128 (by decide) hok119 hok128

def hc117 : HCert := HCert.splitP 5 67405 hc118 hc129
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33702, none, 1, none⟩] 5 67405 hc118 hc129 (by decide) hok118 hok129

def hc115 : HCert := HCert.splitP 5 33701 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33686, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨33686, none, 1, none⟩] 5 33701 hc116 hc117 (by decide) hok116 hok117

def hc109 : HCert := HCert.splitP 5 33685 hc110 hc115
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16842, none, 1, none⟩] 5 33685 hc110 hc115 (by decide) hok110 hok115

def hc107 : HCert := HCert.splitP 5 16841 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16838, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨16838, none, 1, none⟩] 5 16841 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 16837 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8418, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8418, none, 1, none⟩] 5 16837 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 5 8417 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8402, none, 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨8402, none, 1, none⟩] 5 8417 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 5 8401 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4200, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4200, none, 1, none⟩] 5 8401 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitP 5 4199 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4198, none, 1, none⟩] hc99 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨4198, none, 1, none⟩] 5 4199 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 5 4197 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨2098, none, 1, none⟩] hc97 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨2098, none, 1, none⟩] 5 4197 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitP 5 2097 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1048, none, 1, none⟩] hc95 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1048, none, 1, none⟩] 5 2097 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitP 5 1047 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1042, none, 1, none⟩] hc93 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨1042, none, 1, none⟩] 5 1047 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitP 5 1041 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨520, none, 1, none⟩] hc91 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨520, none, 1, none⟩] 5 1041 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitP 5 519 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨514, none, 1, none⟩] hc89 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨514, none, 1, none⟩] 5 519 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitP 5 513 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨256, none, 1, none⟩] hc87 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨256, none, 1, none⟩] 5 513 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitP 5 255 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨254, none, 1, none⟩] hc85 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨254, none, 1, none⟩] 5 255 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitP 5 253 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨126, none, 1, none⟩] hc83 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 8, none⟩, ⟨126, none, 1, none⟩] 5 253 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitE 4 7 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 7, none⟩, ⟨126, none, 1, none⟩] hc81 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 7, none⟩, ⟨126, none, 1, none⟩] 4 7 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitE 4 6 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc79 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 4 6 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitE 2 7 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc77 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 2 7 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitE 2 6 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc75 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 2 6 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitE 1 7 hc74 hc75
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc73 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 1 7 hc74 hc75 (by decide) hok74 hok75

def hc71 : HCert := HCert.splitE 1 6 hc72 hc73
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc71 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 1 6 hc72 hc73 (by decide) hok72 hok73

def hc69 : HCert := HCert.splitE 0 7 hc70 hc71
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc69 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 0 7 hc70 hc71 (by decide) hok70 hok71

def hc67 : HCert := HCert.splitE 0 6 hc68 hc69
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] hc67 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 6, none⟩, ⟨126, none, 1, none⟩] 0 6 hc68 hc69 (by decide) hok68 hok69

def hc65 : HCert := HCert.splitE 4 5 hc66 hc67
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, none⟩, ⟨126, none, 1, none⟩] hc65 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, none⟩, ⟨126, none, 1, none⟩] 4 5 hc66 hc67 (by decide) hok66 hok67

def hc63 : HCert := HCert.splitE 1 5 hc64 hc65
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, none⟩, ⟨126, none, 1, none⟩] hc63 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 5, none⟩, ⟨126, none, 1, none⟩] 1 5 hc64 hc65 (by decide) hok64 hok65

def hc61 : HCert := HCert.splitE 4 4 hc62 hc63
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc61 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 4 4 hc62 hc63 (by decide) hok62 hok63

def hc59 : HCert := HCert.splitE 2 5 hc60 hc61
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc59 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 2 5 hc60 hc61 (by decide) hok60 hok61

def hc57 : HCert := HCert.splitE 2 4 hc58 hc59
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc57 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 2 4 hc58 hc59 (by decide) hok58 hok59

def hc55 : HCert := HCert.splitE 1 4 hc56 hc57
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc55 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 1 4 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitE 0 5 hc54 hc55
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc53 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 0 5 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitE 0 4 hc52 hc53
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] hc51 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 4, none⟩, ⟨126, none, 1, none⟩] 0 4 hc52 hc53 (by decide) hok52 hok53

def hc49 : HCert := HCert.splitE 4 3 hc50 hc51
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 3, none⟩, ⟨126, none, 1, none⟩] hc49 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 3, none⟩, ⟨126, none, 1, none⟩] 4 3 hc50 hc51 (by decide) hok50 hok51

def hc47 : HCert := HCert.splitE 4 2 hc48 hc49
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc47 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 4 2 hc48 hc49 (by decide) hok48 hok49

def hc45 : HCert := HCert.splitE 2 3 hc46 hc47
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc45 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 2 3 hc46 hc47 (by decide) hok46 hok47

def hc43 : HCert := HCert.splitE 2 2 hc44 hc45
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc43 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 2 2 hc44 hc45 (by decide) hok44 hok45

def hc41 : HCert := HCert.splitE 1 3 hc42 hc43
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc41 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 1 3 hc42 hc43 (by decide) hok42 hok43

def hc39 : HCert := HCert.splitE 1 2 hc40 hc41
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc39 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 1 2 hc40 hc41 (by decide) hok40 hok41

def hc37 : HCert := HCert.splitE 0 3 hc38 hc39
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc37 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 0 3 hc38 hc39 (by decide) hok38 hok39

def hc35 : HCert := HCert.splitE 0 2 hc36 hc37
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] hc35 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 2, none⟩, ⟨126, none, 1, none⟩] 0 2 hc36 hc37 (by decide) hok36 hok37

def hc33 : HCert := HCert.splitE 4 1 hc34 hc35
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc33 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, (some 1)⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] 4 1 hc34 hc35 (by decide) hok34 hok35

def hc32 : HCert := HCert.splitE 3 1 hc33 hc130
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc32 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] 3 1 hc33 hc130 (by decide) hok33 hok130

def hc30 : HCert := HCert.splitE 1 1 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc30 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] 1 1 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitE 2 1 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc28 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] 2 1 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitE 0 1 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] hc26 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨126, none, 1, none⟩] 0 1 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 5 125 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩] 5 125 hc25 hc26 (by decide) hok25 hok26

def hc23 : HCert := HCert.tight 4 hc24
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨90, none, 1, none⟩] hc23 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨90, none, 1, none⟩] 4 hc24 (by decide) hok24

def hc22 : HCert := HCert.splitP 4 112 hc23 hc131
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, none, 1, none⟩, ⟨90, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨112, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 112 hc23 hc131 (by decide) hok23 hok131

def hc20 : HCert := HCert.splitP 4 111 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨109, none, 1, none⟩, ⟨90, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨109, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 111 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 108 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨108, none, 1, none⟩, ⟨90, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨108, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 108 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 107 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨107, none, 1, none⟩, ⟨90, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨107, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 107 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 106 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨106, none, 1, none⟩, ⟨90, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨106, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 106 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 105 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨103, none, 1, none⟩, ⟨90, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨103, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 105 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 102 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨102, none, 1, none⟩, ⟨90, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨102, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 102 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 101 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨101, none, 1, none⟩, ⟨90, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨101, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 101 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 100 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨100, none, 1, none⟩, ⟨90, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨100, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 100 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 99 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨97, none, 1, none⟩, ⟨90, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨97, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 99 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 96 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨96, none, 1, none⟩, ⟨90, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨96, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 96 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 95 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨90, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨90, none, 1, none⟩] 4 95 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨90, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R63Box

#print axioms LibAOmega6Q5R63Box.cert_ok

#print axioms LibAOmega6Q5R63Box.hok1
#print axioms LibAOmega6Q5R63Box.hok3
#print axioms LibAOmega6Q5R63Box.hok5
#print axioms LibAOmega6Q5R63Box.hok7
#print axioms LibAOmega6Q5R63Box.hok9
#print axioms LibAOmega6Q5R63Box.hok11
#print axioms LibAOmega6Q5R63Box.hok13
#print axioms LibAOmega6Q5R63Box.hok15
#print axioms LibAOmega6Q5R63Box.hok17
#print axioms LibAOmega6Q5R63Box.hok19
#print axioms LibAOmega6Q5R63Box.hok21
#print axioms LibAOmega6Q5R63Box.hok25
#print axioms LibAOmega6Q5R63Box.hok27
#print axioms LibAOmega6Q5R63Box.hok29
#print axioms LibAOmega6Q5R63Box.hok31
#print axioms LibAOmega6Q5R63Box.hok34
#print axioms LibAOmega6Q5R63Box.hok36
#print axioms LibAOmega6Q5R63Box.hok38
#print axioms LibAOmega6Q5R63Box.hok40
#print axioms LibAOmega6Q5R63Box.hok42
#print axioms LibAOmega6Q5R63Box.hok44
#print axioms LibAOmega6Q5R63Box.hok46
#print axioms LibAOmega6Q5R63Box.hok48
#print axioms LibAOmega6Q5R63Box.hok50
#print axioms LibAOmega6Q5R63Box.hok52
#print axioms LibAOmega6Q5R63Box.hok54
#print axioms LibAOmega6Q5R63Box.hok56
#print axioms LibAOmega6Q5R63Box.hok58
#print axioms LibAOmega6Q5R63Box.hok60
#print axioms LibAOmega6Q5R63Box.hok62
#print axioms LibAOmega6Q5R63Box.hok64
#print axioms LibAOmega6Q5R63Box.hok66
#print axioms LibAOmega6Q5R63Box.hok68
#print axioms LibAOmega6Q5R63Box.hok70
#print axioms LibAOmega6Q5R63Box.hok72
#print axioms LibAOmega6Q5R63Box.hok74
#print axioms LibAOmega6Q5R63Box.hok76
#print axioms LibAOmega6Q5R63Box.hok78
#print axioms LibAOmega6Q5R63Box.hok80
#print axioms LibAOmega6Q5R63Box.hok82
#print axioms LibAOmega6Q5R63Box.hok84
#print axioms LibAOmega6Q5R63Box.hok86
#print axioms LibAOmega6Q5R63Box.hok88
#print axioms LibAOmega6Q5R63Box.hok90
#print axioms LibAOmega6Q5R63Box.hok92
#print axioms LibAOmega6Q5R63Box.hok94
#print axioms LibAOmega6Q5R63Box.hok96
#print axioms LibAOmega6Q5R63Box.hok98
#print axioms LibAOmega6Q5R63Box.hok100
#print axioms LibAOmega6Q5R63Box.hok102
#print axioms LibAOmega6Q5R63Box.hok104
#print axioms LibAOmega6Q5R63Box.hok106
#print axioms LibAOmega6Q5R63Box.hok108
#print axioms LibAOmega6Q5R63Box.hok112
#print axioms LibAOmega6Q5R63Box.hok113
#print axioms LibAOmega6Q5R63Box.hok114
#print axioms LibAOmega6Q5R63Box.hok116
#print axioms LibAOmega6Q5R63Box.hok123
#print axioms LibAOmega6Q5R63Box.hok124
#print axioms LibAOmega6Q5R63Box.hok125
#print axioms LibAOmega6Q5R63Box.hok126
#print axioms LibAOmega6Q5R63Box.hok127
#print axioms LibAOmega6Q5R63Box.hok128
#print axioms LibAOmega6Q5R63Box.hok129
#print axioms LibAOmega6Q5R63Box.hok130
#print axioms LibAOmega6Q5R63Box.hok131
#print axioms LibAOmega6Q5R63Box.hok111
#print axioms LibAOmega6Q5R63Box.hok110
#print axioms LibAOmega6Q5R63Box.hok122
#print axioms LibAOmega6Q5R63Box.hok121
#print axioms LibAOmega6Q5R63Box.hok120
#print axioms LibAOmega6Q5R63Box.hok119
#print axioms LibAOmega6Q5R63Box.hok118
#print axioms LibAOmega6Q5R63Box.hok117
#print axioms LibAOmega6Q5R63Box.hok115
#print axioms LibAOmega6Q5R63Box.hok109
#print axioms LibAOmega6Q5R63Box.hok107
#print axioms LibAOmega6Q5R63Box.hok105
#print axioms LibAOmega6Q5R63Box.hok103
#print axioms LibAOmega6Q5R63Box.hok101
#print axioms LibAOmega6Q5R63Box.hok99
#print axioms LibAOmega6Q5R63Box.hok97
#print axioms LibAOmega6Q5R63Box.hok95
#print axioms LibAOmega6Q5R63Box.hok93
#print axioms LibAOmega6Q5R63Box.hok91
#print axioms LibAOmega6Q5R63Box.hok89
#print axioms LibAOmega6Q5R63Box.hok87
#print axioms LibAOmega6Q5R63Box.hok85
#print axioms LibAOmega6Q5R63Box.hok83
#print axioms LibAOmega6Q5R63Box.hok81
#print axioms LibAOmega6Q5R63Box.hok79
#print axioms LibAOmega6Q5R63Box.hok77
#print axioms LibAOmega6Q5R63Box.hok75
#print axioms LibAOmega6Q5R63Box.hok73
#print axioms LibAOmega6Q5R63Box.hok71
#print axioms LibAOmega6Q5R63Box.hok69
#print axioms LibAOmega6Q5R63Box.hok67
#print axioms LibAOmega6Q5R63Box.hok65
#print axioms LibAOmega6Q5R63Box.hok63
#print axioms LibAOmega6Q5R63Box.hok61
#print axioms LibAOmega6Q5R63Box.hok59
#print axioms LibAOmega6Q5R63Box.hok57
#print axioms LibAOmega6Q5R63Box.hok55
#print axioms LibAOmega6Q5R63Box.hok53
#print axioms LibAOmega6Q5R63Box.hok51
#print axioms LibAOmega6Q5R63Box.hok49
#print axioms LibAOmega6Q5R63Box.hok47
#print axioms LibAOmega6Q5R63Box.hok45
#print axioms LibAOmega6Q5R63Box.hok43
#print axioms LibAOmega6Q5R63Box.hok41
#print axioms LibAOmega6Q5R63Box.hok39
#print axioms LibAOmega6Q5R63Box.hok37
#print axioms LibAOmega6Q5R63Box.hok35
#print axioms LibAOmega6Q5R63Box.hok33
#print axioms LibAOmega6Q5R63Box.hok32
#print axioms LibAOmega6Q5R63Box.hok30
#print axioms LibAOmega6Q5R63Box.hok28
#print axioms LibAOmega6Q5R63Box.hok26
#print axioms LibAOmega6Q5R63Box.hok24
#print axioms LibAOmega6Q5R63Box.hok23
#print axioms LibAOmega6Q5R63Box.hok22
#print axioms LibAOmega6Q5R63Box.hok20
#print axioms LibAOmega6Q5R63Box.hok18
#print axioms LibAOmega6Q5R63Box.hok16
#print axioms LibAOmega6Q5R63Box.hok14
#print axioms LibAOmega6Q5R63Box.hok12
#print axioms LibAOmega6Q5R63Box.hok10
#print axioms LibAOmega6Q5R63Box.hok8
#print axioms LibAOmega6Q5R63Box.hok6
#print axioms LibAOmega6Q5R63Box.hok4
#print axioms LibAOmega6Q5R63Box.hok2
#print axioms LibAOmega6Q5R63Box.hok0
