/-
  hodge/MailletCert359D.lean — T41 (goal G849g): the Maillet matrix for p = 359, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 179),
  by the formula rowA (tools/maillet_cert_blk.py); the 12 row blocks of B are in hodge/MailletCert359B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert359D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 179).map (fun t => rowA (358 + 1) t (rng 1 179))

end MailletCert359D
