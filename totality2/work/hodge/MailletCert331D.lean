/-
  hodge/MailletCert331D.lean — T41 (goal G849g): the Maillet matrix for p = 331, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 165),
  by the formula rowA (tools/maillet_cert_blk.py); the 11 row blocks of B are in hodge/MailletCert331B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert331D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 165).map (fun t => rowA (330 + 1) t (rng 1 165))

end MailletCert331D
