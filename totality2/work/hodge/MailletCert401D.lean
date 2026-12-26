/-
  hodge/MailletCert401D.lean — T41 (goal G849g): the Maillet matrix for p = 401, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 200),
  by the formula rowA (tools/maillet_cert_blk.py); the 13 row blocks of B are in hodge/MailletCert401B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert401D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 200).map (fun t => rowA (400 + 1) t (rng 1 200))

end MailletCert401D
