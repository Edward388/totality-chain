/-
  hodge/MailletCert383D.lean — T41 (goal G849g): the Maillet matrix for p = 383, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 191),
  by the formula rowA (tools/maillet_cert_blk.py); the 12 row blocks of B are in hodge/MailletCert383B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert383D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 191).map (fun t => rowA (382 + 1) t (rng 1 191))

end MailletCert383D
