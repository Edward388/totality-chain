/-
  hodge/MailletCert283D.lean — T41 (goal G849g): the Maillet matrix for p = 283, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 141),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert283B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert283D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 141).map (fun t => rowA (282 + 1) t (rng 1 141))

end MailletCert283D
