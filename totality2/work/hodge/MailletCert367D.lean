/-
  hodge/MailletCert367D.lean — T41 (goal G849g): the Maillet matrix for p = 367, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 183),
  by the formula rowA (tools/maillet_cert_blk.py); the 12 row blocks of B are in hodge/MailletCert367B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert367D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 183).map (fun t => rowA (366 + 1) t (rng 1 183))

end MailletCert367D
