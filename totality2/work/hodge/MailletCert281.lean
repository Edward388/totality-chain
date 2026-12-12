/-
  hodge/MailletCert281.lean — T41 (goals G849b, G849c, G849g): for p = 281 the 140 × 140 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 140) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 14456238040355077275182435284803873392860376857780148314687804454 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 281) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert281B0
import hodge.MailletCert281B1
import hodge.MailletCert281B2
import hodge.MailletCert281B3
import hodge.MailletCert281B4
import hodge.MailletCert281B5
import hodge.MailletCert281B6
import hodge.MailletCert281B7
import hodge.MailletCert281B8

set_option maxHeartbeats 0

namespace MailletCert281
open MailletLin MailletBridge

def A : List (List Int) := MailletCert281D.A
def B : List (List Int) := MailletCert281B0.B0 ++ (MailletCert281B1.B1 ++ (MailletCert281B2.B2 ++ (MailletCert281B3.B3 ++ (MailletCert281B4.B4 ++ (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8))))))))

theorem A_def : A = (rng 1 140).map (fun t => rowA (280 + 1) t (rng 1 140)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 140 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 140 B A = sid 14456238040355077275182435284803873392860376857780148314687804454 140 :=
  CertSplit2.cert_suffix 140 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140) MailletCert281D.A MailletCert281B0.B0 (MailletCert281B1.B1 ++ (MailletCert281B2.B2 ++ (MailletCert281B3.B3 ++ (MailletCert281B4.B4 ++ (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8)))))))) MailletCert281B0.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140)) MailletCert281D.A MailletCert281B1.B1 (MailletCert281B2.B2 ++ (MailletCert281B3.B3 ++ (MailletCert281B4.B4 ++ (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8))))))) MailletCert281B1.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140))) MailletCert281D.A MailletCert281B2.B2 (MailletCert281B3.B3 ++ (MailletCert281B4.B4 ++ (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8)))))) MailletCert281B2.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140)))) MailletCert281D.A MailletCert281B3.B3 (MailletCert281B4.B4 ++ (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8))))) MailletCert281B3.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140))))) MailletCert281D.A MailletCert281B4.B4 (MailletCert281B5.B5 ++ (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8)))) MailletCert281B4.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140)))))) MailletCert281D.A MailletCert281B5.B5 (MailletCert281B6.B6 ++ (MailletCert281B7.B7 ++ (MailletCert281B8.B8))) MailletCert281B5.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140))))))) MailletCert281D.A MailletCert281B6.B6 (MailletCert281B7.B7 ++ (MailletCert281B8.B8)) MailletCert281B6.blk
    (CertSplit2.cert_suffix 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140)))))))) MailletCert281D.A MailletCert281B7.B7 (MailletCert281B8.B8) MailletCert281B7.blk
    (CertSplit2.cert_last 140 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 14456238040355077275182435284803873392860376857780148314687804454 140))))))))) MailletCert281D.A MailletCert281B8.B8 MailletCert281B8.blk rfl))))))))

theorem d_ne : (14456238040355077275182435284803873392860376857780148314687804454 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 140 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 140) (h0 : mv A g = zeros 140) : g = zeros 140 :=
  kernel_zero 140 14456238040355077275182435284803873392860376857780148314687804454 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 280 140 = true := rfl

/-- **Balanced ⇒ pairs for p = 281.** A list with entries in (0, 281) that is balanced for 1 ≤ t ≤ 140
    has as many copies of x as of 281 − x for every 1 ≤ x ≤ 140 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 281)
    (hb : ∀ t, 1 ≤ t → t < 1 + 140 → tsum 281 t c + tsum 281 t c = c.length * 281) :
    (rng 1 140).all (fun x => Nat.beq (cnt x c) (cnt (281 - x) c)) = true :=
  pairs_of_bal 280 140 14456238040355077275182435284803873392860376857780148314687804454 d_ne A B len cert A_def delta c hr hb

end MailletCert281

#print axioms MailletCert281.A_def
#print axioms MailletCert281.len
#print axioms MailletCert281.cert
#print axioms MailletCert281.d_ne
#print axioms MailletCert281.kernel
#print axioms MailletCert281.delta
#print axioms MailletCert281.pairs
