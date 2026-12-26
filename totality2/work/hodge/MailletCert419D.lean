/-
  hodge/MailletCert419D.lean — T41 (goal G849g): the Maillet matrix for p = 419, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 209),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert419B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert419D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 209).map (fun t => rowA (418 + 1) t (rng 1 209))

end MailletCert419D
