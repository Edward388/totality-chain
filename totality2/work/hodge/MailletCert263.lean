/-
  hodge/MailletCert263.lean — T41 (goals G849b, G849c, G849g): for p = 263 the 131 × 131 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 131) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 228733091344297940435606568512689404276667019126829441444598 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 263) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert263B0
import hodge.MailletCert263B1
import hodge.MailletCert263B2
import hodge.MailletCert263B3
import hodge.MailletCert263B4
import hodge.MailletCert263B5
import hodge.MailletCert263B6
import hodge.MailletCert263B7
import hodge.MailletCert263B8

set_option maxHeartbeats 0

namespace MailletCert263
open MailletLin MailletBridge

def A : List (List Int) := MailletCert263D.A
def B : List (List Int) := MailletCert263B0.B0 ++ (MailletCert263B1.B1 ++ (MailletCert263B2.B2 ++ (MailletCert263B3.B3 ++ (MailletCert263B4.B4 ++ (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8))))))))

theorem A_def : A = (rng 1 131).map (fun t => rowA (262 + 1) t (rng 1 131)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 131 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 131 B A = sid 228733091344297940435606568512689404276667019126829441444598 131 :=
  CertSplit2.cert_suffix 131 16 (sid 228733091344297940435606568512689404276667019126829441444598 131) MailletCert263D.A MailletCert263B0.B0 (MailletCert263B1.B1 ++ (MailletCert263B2.B2 ++ (MailletCert263B3.B3 ++ (MailletCert263B4.B4 ++ (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8)))))))) MailletCert263B0.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131)) MailletCert263D.A MailletCert263B1.B1 (MailletCert263B2.B2 ++ (MailletCert263B3.B3 ++ (MailletCert263B4.B4 ++ (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8))))))) MailletCert263B1.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131))) MailletCert263D.A MailletCert263B2.B2 (MailletCert263B3.B3 ++ (MailletCert263B4.B4 ++ (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8)))))) MailletCert263B2.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131)))) MailletCert263D.A MailletCert263B3.B3 (MailletCert263B4.B4 ++ (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8))))) MailletCert263B3.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131))))) MailletCert263D.A MailletCert263B4.B4 (MailletCert263B5.B5 ++ (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8)))) MailletCert263B4.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131)))))) MailletCert263D.A MailletCert263B5.B5 (MailletCert263B6.B6 ++ (MailletCert263B7.B7 ++ (MailletCert263B8.B8))) MailletCert263B5.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131))))))) MailletCert263D.A MailletCert263B6.B6 (MailletCert263B7.B7 ++ (MailletCert263B8.B8)) MailletCert263B6.blk
    (CertSplit2.cert_suffix 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131)))))))) MailletCert263D.A MailletCert263B7.B7 (MailletCert263B8.B8) MailletCert263B7.blk
    (CertSplit2.cert_last 131 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 228733091344297940435606568512689404276667019126829441444598 131))))))))) MailletCert263D.A MailletCert263B8.B8 MailletCert263B8.blk rfl))))))))

theorem d_ne : (228733091344297940435606568512689404276667019126829441444598 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 131 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 131) (h0 : mv A g = zeros 131) : g = zeros 131 :=
  kernel_zero 131 228733091344297940435606568512689404276667019126829441444598 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 262 131 = true := rfl

/-- **Balanced ⇒ pairs for p = 263.** A list with entries in (0, 263) that is balanced for 1 ≤ t ≤ 131
    has as many copies of x as of 263 − x for every 1 ≤ x ≤ 131 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 263)
    (hb : ∀ t, 1 ≤ t → t < 1 + 131 → tsum 263 t c + tsum 263 t c = c.length * 263) :
    (rng 1 131).all (fun x => Nat.beq (cnt x c) (cnt (263 - x) c)) = true :=
  pairs_of_bal 262 131 228733091344297940435606568512689404276667019126829441444598 d_ne A B len cert A_def delta c hr hb

end MailletCert263

#print axioms MailletCert263.A_def
#print axioms MailletCert263.len
#print axioms MailletCert263.cert
#print axioms MailletCert263.d_ne
#print axioms MailletCert263.kernel
#print axioms MailletCert263.delta
#print axioms MailletCert263.pairs
