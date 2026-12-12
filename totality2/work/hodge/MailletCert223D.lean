/-
  hodge/MailletCert223D.lean — T41 (goal G849g): the Maillet matrix for p = 223, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 111),
  by the formula rowA (tools/maillet_cert_blk.py); the 7 row blocks of B are in hodge/MailletCert223B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert223D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 111).map (fun t => rowA (222 + 1) t (rng 1 111))

end MailletCert223D
