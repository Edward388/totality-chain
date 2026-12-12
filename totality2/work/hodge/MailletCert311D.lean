/-
  hodge/MailletCert311D.lean — T41 (goal G849g): the Maillet matrix for p = 311, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 155),
  by the formula rowA (tools/maillet_cert_blk.py); the 10 row blocks of B are in hodge/MailletCert311B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert311D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 155).map (fun t => rowA (310 + 1) t (rng 1 155))

end MailletCert311D
