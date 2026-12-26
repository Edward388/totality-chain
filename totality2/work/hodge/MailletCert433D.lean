/-
  hodge/MailletCert433D.lean — T41 (goal G849g): the Maillet matrix for p = 433, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 216),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert433B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert433D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 216).map (fun t => rowA (432 + 1) t (rng 1 216))

end MailletCert433D
