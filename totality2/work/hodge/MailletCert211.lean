/-
  hodge/MailletCert211.lean — T41 (goals G849b, G849c, G849g): for p = 211 the 105 × 105 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 105) is invertible over ℚ: an integer matrix B (assembled from 7 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 73945282770547771383476050128395277150522 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 211) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert211B0
import hodge.MailletCert211B1
import hodge.MailletCert211B2
import hodge.MailletCert211B3
import hodge.MailletCert211B4
import hodge.MailletCert211B5
import hodge.MailletCert211B6

set_option maxHeartbeats 0

namespace MailletCert211
open MailletLin MailletBridge

def A : List (List Int) := MailletCert211D.A
def B : List (List Int) := MailletCert211B0.B0 ++ (MailletCert211B1.B1 ++ (MailletCert211B2.B2 ++ (MailletCert211B3.B3 ++ (MailletCert211B4.B4 ++ (MailletCert211B5.B5 ++ (MailletCert211B6.B6))))))

theorem A_def : A = (rng 1 105).map (fun t => rowA (210 + 1) t (rng 1 105)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 105 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 105 B A = sid 73945282770547771383476050128395277150522 105 :=
  CertSplit2.cert_suffix 105 16 (sid 73945282770547771383476050128395277150522 105) MailletCert211D.A MailletCert211B0.B0 (MailletCert211B1.B1 ++ (MailletCert211B2.B2 ++ (MailletCert211B3.B3 ++ (MailletCert211B4.B4 ++ (MailletCert211B5.B5 ++ (MailletCert211B6.B6)))))) MailletCert211B0.blk
    (CertSplit2.cert_suffix 105 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105)) MailletCert211D.A MailletCert211B1.B1 (MailletCert211B2.B2 ++ (MailletCert211B3.B3 ++ (MailletCert211B4.B4 ++ (MailletCert211B5.B5 ++ (MailletCert211B6.B6))))) MailletCert211B1.blk
    (CertSplit2.cert_suffix 105 16 (List.drop 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105))) MailletCert211D.A MailletCert211B2.B2 (MailletCert211B3.B3 ++ (MailletCert211B4.B4 ++ (MailletCert211B5.B5 ++ (MailletCert211B6.B6)))) MailletCert211B2.blk
    (CertSplit2.cert_suffix 105 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105)))) MailletCert211D.A MailletCert211B3.B3 (MailletCert211B4.B4 ++ (MailletCert211B5.B5 ++ (MailletCert211B6.B6))) MailletCert211B3.blk
    (CertSplit2.cert_suffix 105 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105))))) MailletCert211D.A MailletCert211B4.B4 (MailletCert211B5.B5 ++ (MailletCert211B6.B6)) MailletCert211B4.blk
    (CertSplit2.cert_suffix 105 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105)))))) MailletCert211D.A MailletCert211B5.B5 (MailletCert211B6.B6) MailletCert211B5.blk
    (CertSplit2.cert_last 105 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73945282770547771383476050128395277150522 105))))))) MailletCert211D.A MailletCert211B6.B6 MailletCert211B6.blk rfl))))))

theorem d_ne : (73945282770547771383476050128395277150522 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 105 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 105) (h0 : mv A g = zeros 105) : g = zeros 105 :=
  kernel_zero 105 73945282770547771383476050128395277150522 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 210 105 = true := rfl

/-- **Balanced ⇒ pairs for p = 211.** A list with entries in (0, 211) that is balanced for 1 ≤ t ≤ 105
    has as many copies of x as of 211 − x for every 1 ≤ x ≤ 105 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 211)
    (hb : ∀ t, 1 ≤ t → t < 1 + 105 → tsum 211 t c + tsum 211 t c = c.length * 211) :
    (rng 1 105).all (fun x => Nat.beq (cnt x c) (cnt (211 - x) c)) = true :=
  pairs_of_bal 210 105 73945282770547771383476050128395277150522 d_ne A B len cert A_def delta c hr hb

end MailletCert211

#print axioms MailletCert211.A_def
#print axioms MailletCert211.len
#print axioms MailletCert211.cert
#print axioms MailletCert211.d_ne
#print axioms MailletCert211.kernel
#print axioms MailletCert211.delta
#print axioms MailletCert211.pairs
