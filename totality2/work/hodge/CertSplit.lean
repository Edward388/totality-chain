/-
  hodge/CertSplit.lean — T41 (goal G865g, tool): splitting an integer certificate B · A = d · I (hodge/MailletLin, used by
  FamCert<p> and MailletCert<p>) into row blocks, so that each block is checked by its own rfl (one block per file or
  per Kamiak task) and the full certificate follows by concatenation.
    lcs_append      the rows of (B₁ ++ B₂) · A are the rows of B₁ · A followed by those of B₂ · A
    take_drop'      L.take k ++ L.drop k = L
    cert_split      lcs B₁ A = (sid d n).take k  and  lcs B₂ A = (sid d n).drop k  ⇒  lcs (B₁ ++ B₂) A = sid d n
    cert_split3     the same with three blocks
  Lean 4 core plus hodge/MailletLin.
-/
import hodge.MailletLin

namespace CertSplit
open MailletLin

theorem lcs_append (n : Nat) (A : List (List Int)) :
    ∀ B1 B2 : List (List Int), lcs n (B1 ++ B2) A = lcs n B1 A ++ lcs n B2 A
  | [], _ => rfl
  | b :: bs, B2 => congrArg (lc n b A :: ·) (lcs_append n A bs B2)

theorem take_drop' {α : Type} : ∀ (k : Nat) (L : List α), L.take k ++ L.drop k = L
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => congrArg (a :: ·) (take_drop' k l)

theorem cert_split (n k : Nat) (d : Int) (A B1 B2 : List (List Int))
    (h1 : lcs n B1 A = (sid d n).take k) (h2 : lcs n B2 A = (sid d n).drop k) :
    lcs n (B1 ++ B2) A = sid d n := by
  rw [lcs_append, h1, h2]
  exact take_drop' k (sid d n)

theorem cert_split3 (n k1 k2 : Nat) (d : Int) (A B1 B2 B3 : List (List Int))
    (h1 : lcs n B1 A = (sid d n).take k1)
    (h2 : lcs n B2 A = ((sid d n).drop k1).take k2)
    (h3 : lcs n B3 A = ((sid d n).drop k1).drop k2) :
    lcs n (B1 ++ (B2 ++ B3)) A = sid d n := by
  rw [lcs_append, lcs_append, h1, h2, h3, take_drop' k2 ((sid d n).drop k1)]
  exact take_drop' k1 (sid d n)

end CertSplit

#print axioms CertSplit.lcs_append
#print axioms CertSplit.take_drop'
#print axioms CertSplit.cert_split
#print axioms CertSplit.cert_split3
