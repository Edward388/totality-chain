/-
  lib/AOmega6Q5R18Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R18 above the chunks (9 inner nodes, 1 holes, 8 chunks in 2 modules, 35134 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R18C00
import lib.AOmega6Q5R18C01

set_option maxRecDepth 100000

namespace LibAOmega6Q5R18Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R18C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨198, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R18C00.ok1

def hc6 : HCert := HCert.base LibAOmega6Q5R18C00.c6
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨198, none, 1, none⟩] hc6 = true := base_okH LibAOmega6Q5R18C00.ok6

def hc8 : HCert := HCert.base LibAOmega6Q5R18C00.c8
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨198, none, 1, none⟩] hc8 = true := base_okH LibAOmega6Q5R18C00.ok8

def hc10 : HCert := HCert.base LibAOmega6Q5R18C00.c10
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨198, none, 1, none⟩] hc10 = true := base_okH LibAOmega6Q5R18C00.ok10

def hc12 : HCert := HCert.base LibAOmega6Q5R18C00.c12
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨198, none, 1, none⟩] hc12 = true := base_okH LibAOmega6Q5R18C00.ok12

def hc14 : HCert := HCert.base LibAOmega6Q5R18C00.c14
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨198, none, 1, none⟩] hc14 = true := base_okH LibAOmega6Q5R18C00.ok14

def hc16 : HCert := HCert.base LibAOmega6Q5R18C00.c16
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨198, none, 1, none⟩] hc16 = true := base_okH LibAOmega6Q5R18C00.ok16

def hc17 : HCert := HCert.base LibAOmega6Q5R18C01.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨227, none, 1, none⟩, ⟨198, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R18C01.ok17

def hc4 : HCert := HCert.hole
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨199, none, 1, none⟩] hc4 = true := hole_okH (by decide)

def hc3 : HCert := HCert.tight 4 hc4
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨198, none, 1, none⟩] hc3 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨198, none, 1, none⟩] 4 hc4 (by decide) hok4

def hc15 : HCert := HCert.splitP 4 226 hc16 hc17
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨226, none, 1, none⟩, ⟨198, none, 1, none⟩] hc15 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨226, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 226 hc16 hc17 (by decide) hok16 hok17

def hc13 : HCert := HCert.splitP 4 225 hc14 hc15
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨223, none, 1, none⟩, ⟨198, none, 1, none⟩] hc13 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨223, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 225 hc14 hc15 (by decide) hok14 hok15

def hc11 : HCert := HCert.splitP 4 222 hc12 hc13
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨222, none, 1, none⟩, ⟨198, none, 1, none⟩] hc11 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨222, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 222 hc12 hc13 (by decide) hok12 hok13

def hc9 : HCert := HCert.splitP 4 221 hc10 hc11
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨211, none, 1, none⟩, ⟨198, none, 1, none⟩] hc9 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨211, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 221 hc10 hc11 (by decide) hok10 hok11

def hc7 : HCert := HCert.splitP 4 210 hc8 hc9
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨210, none, 1, none⟩, ⟨198, none, 1, none⟩] hc7 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨210, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 210 hc8 hc9 (by decide) hok8 hok9

def hc5 : HCert := HCert.splitP 4 209 hc6 hc7
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨199, none, 1, none⟩, ⟨198, none, 1, none⟩] hc5 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨199, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 209 hc6 hc7 (by decide) hok6 hok7

def hc2 : HCert := HCert.splitP 4 198 hc3 hc5
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨198, none, 1, none⟩, ⟨198, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨198, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 198 hc3 hc5 (by decide) hok3 hok5

def hc0 : HCert := HCert.splitP 4 197 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩] 4 197 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R18Box

#print axioms LibAOmega6Q5R18Box.cert_ok

#print axioms LibAOmega6Q5R18Box.hok1
#print axioms LibAOmega6Q5R18Box.hok6
#print axioms LibAOmega6Q5R18Box.hok8
#print axioms LibAOmega6Q5R18Box.hok10
#print axioms LibAOmega6Q5R18Box.hok12
#print axioms LibAOmega6Q5R18Box.hok14
#print axioms LibAOmega6Q5R18Box.hok16
#print axioms LibAOmega6Q5R18Box.hok17
#print axioms LibAOmega6Q5R18Box.hok4
#print axioms LibAOmega6Q5R18Box.hok3
#print axioms LibAOmega6Q5R18Box.hok15
#print axioms LibAOmega6Q5R18Box.hok13
#print axioms LibAOmega6Q5R18Box.hok11
#print axioms LibAOmega6Q5R18Box.hok9
#print axioms LibAOmega6Q5R18Box.hok7
#print axioms LibAOmega6Q5R18Box.hok5
#print axioms LibAOmega6Q5R18Box.hok2
#print axioms LibAOmega6Q5R18Box.hok0
