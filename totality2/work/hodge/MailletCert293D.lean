/-
  hodge/MailletCert293D.lean — T41 (goal G849g): the Maillet matrix for p = 293, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 146),
  by the formula rowA (tools/maillet_cert_blk.py); the 10 row blocks of B are in hodge/MailletCert293B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert293D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 146).map (fun t => rowA (292 + 1) t (rng 1 146))

end MailletCert293D
