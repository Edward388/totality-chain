/-
  hodge/MailletCert241D.lean — T41 (goal G849g): the Maillet matrix for p = 241, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 120),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert241B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert241D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 120).map (fun t => rowA (240 + 1) t (rng 1 120))

end MailletCert241D
