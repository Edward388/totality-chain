/-
  lib/AOmega6Q5R26Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R26 above the chunks (3 inner nodes, 1 holes, 2 chunks in 1 modules, 9030 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R26C00

set_option maxRecDepth 100000

namespace LibAOmega6Q5R26Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R26C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨42, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R26C00.ok1

def hc5 : HCert := HCert.base LibAOmega6Q5R26C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨43, none, 1, none⟩, ⟨42, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R26C00.ok5

def hc4 : HCert := HCert.hole
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩] hc4 = true := hole_okH (by decide)

def hc3 : HCert := HCert.tight 4 hc4
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨42, none, 1, none⟩] hc3 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨42, none, 1, none⟩] 4 hc4 (by decide) hok4

def hc2 : HCert := HCert.splitP 4 42 hc3 hc5
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨42, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨42, none, 1, none⟩] 4 42 hc3 hc5 (by decide) hok3 hok5

def hc0 : HCert := HCert.splitP 4 41 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] 4 41 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R26Box

#print axioms LibAOmega6Q5R26Box.cert_ok

#print axioms LibAOmega6Q5R26Box.hok1
#print axioms LibAOmega6Q5R26Box.hok5
#print axioms LibAOmega6Q5R26Box.hok4
#print axioms LibAOmega6Q5R26Box.hok3
#print axioms LibAOmega6Q5R26Box.hok2
#print axioms LibAOmega6Q5R26Box.hok0
