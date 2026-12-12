/-
  hodge/MailletCert337D.lean — T41 (goal G849g): the Maillet matrix for p = 337, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 168),
  by the formula rowA (tools/maillet_cert_blk.py); the 11 row blocks of B are in hodge/MailletCert337B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert337D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 168).map (fun t => rowA (336 + 1) t (rng 1 168))

end MailletCert337D
