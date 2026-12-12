/-
  hodge/MailletCert211D.lean — T41 (goal G849g): the Maillet matrix for p = 211, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 105),
  by the formula rowA (tools/maillet_cert_blk.py); the 7 row blocks of B are in hodge/MailletCert211B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert211D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 105).map (fun t => rowA (210 + 1) t (rng 1 105))

end MailletCert211D
