/-
  hodge/MailletCert409D.lean — T41 (goal G849g): the Maillet matrix for p = 409, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 204),
  by the formula rowA (tools/maillet_cert_blk.py); the 13 row blocks of B are in hodge/MailletCert409B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert409D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 204).map (fun t => rowA (408 + 1) t (rng 1 204))

end MailletCert409D
