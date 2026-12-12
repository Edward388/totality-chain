/-
  hodge/CertSplit2.lean — T41 (goal G865g, tool): the block step of hodge/CertSplit for an arbitrary target list, so
  that K row blocks chain: block i is checked against ((d·I).drop k)…drop k).take k (i nested drops), and
  cert_suffix glues block i to the rest.
    cert_suffix    lcs B₁ A = L.take k  and  lcs B₂ A = L.drop k  ⇒  lcs (B₁ ++ B₂) A = L
    cert_last      lcs B A = L.take k  and  L.drop k = []  ⇒  lcs B A = L
  Lean 4 core plus hodge/CertSplit.
-/
import hodge.CertSplit

namespace CertSplit2
open MailletLin CertSplit

theorem cert_suffix (n k : Nat) (L A B1 B2 : List (List Int))
    (h1 : lcs n B1 A = L.take k) (h2 : lcs n B2 A = L.drop k) : lcs n (B1 ++ B2) A = L := by
  rw [lcs_append, h1, h2]
  exact take_drop' k L

theorem append_nil' {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (append_nil' l)

theorem cert_last (n k : Nat) (L A B : List (List Int)) (h1 : lcs n B A = L.take k) (h2 : L.drop k = []) :
    lcs n B A = L := by
  rw [h1]
  have e := take_drop' k L
  rw [h2] at e
  exact (append_nil' _).symm.trans e

end CertSplit2

#print axioms CertSplit2.cert_suffix
#print axioms CertSplit2.append_nil'
#print axioms CertSplit2.cert_last
