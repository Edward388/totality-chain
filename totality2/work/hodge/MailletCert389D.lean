/-
  hodge/MailletCert389D.lean — T41 (goal G849g): the Maillet matrix for p = 389, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 194),
  by the formula rowA (tools/maillet_cert_blk.py); the 13 row blocks of B are in hodge/MailletCert389B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert389D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 194).map (fun t => rowA (388 + 1) t (rng 1 194))

end MailletCert389D
