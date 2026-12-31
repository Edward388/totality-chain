/-
  lib/AOmega6Q5R73Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R73 above the chunks (6 inner nodes, 1 holes, 4 chunks in 1 modules, 17140 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R73C00

set_option maxRecDepth 100000

namespace LibAOmega6Q5R73Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R73C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R73C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R73C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R73C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R73C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R73C00.ok5

def hc10 : HCert := HCert.base LibAOmega6Q5R73C00.c10
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨43, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc10 = true := base_okH LibAOmega6Q5R73C00.ok10

def hc9 : HCert := HCert.hole
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc9 = true := hole_okH (by decide)

def hc8 : HCert := HCert.tight 4 hc9
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨39, none, 1, none⟩] hc8 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨39, none, 1, none⟩] 4 hc9 (by decide) hok9

def hc7 : HCert := HCert.tight 3 hc8
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc7 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 hc8 (by decide) hok8

def hc6 : HCert := HCert.splitP 3 42 hc7 hc10
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨42, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 42 hc7 hc10 (by decide) hok7 hok10

def hc4 : HCert := HCert.splitP 3 41 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨41, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 41 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 3 40 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨40, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 40 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 3 39 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 39 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R73Box

#print axioms LibAOmega6Q5R73Box.cert_ok

#print axioms LibAOmega6Q5R73Box.hok1
#print axioms LibAOmega6Q5R73Box.hok3
#print axioms LibAOmega6Q5R73Box.hok5
#print axioms LibAOmega6Q5R73Box.hok10
#print axioms LibAOmega6Q5R73Box.hok9
#print axioms LibAOmega6Q5R73Box.hok8
#print axioms LibAOmega6Q5R73Box.hok7
#print axioms LibAOmega6Q5R73Box.hok6
#print axioms LibAOmega6Q5R73Box.hok4
#print axioms LibAOmega6Q5R73Box.hok2
#print axioms LibAOmega6Q5R73Box.hok0
