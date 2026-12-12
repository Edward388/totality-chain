/-
  hodge/MailletCert317D.lean — T41 (goal G849g): the Maillet matrix for p = 317, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 158),
  by the formula rowA (tools/maillet_cert_blk.py); the 10 row blocks of B are in hodge/MailletCert317B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert317D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 158).map (fun t => rowA (316 + 1) t (rng 1 158))

end MailletCert317D
