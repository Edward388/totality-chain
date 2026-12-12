/-
  hodge/MailletCert227.lean — T41 (goals G849b, G849c, G849g): for p = 227 the 113 × 113 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 113) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 151833035410092808977542134880724131012570 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 227) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert227B0
import hodge.MailletCert227B1
import hodge.MailletCert227B2
import hodge.MailletCert227B3
import hodge.MailletCert227B4
import hodge.MailletCert227B5
import hodge.MailletCert227B6
import hodge.MailletCert227B7

set_option maxHeartbeats 0

namespace MailletCert227
open MailletLin MailletBridge

def A : List (List Int) := MailletCert227D.A
def B : List (List Int) := MailletCert227B0.B0 ++ (MailletCert227B1.B1 ++ (MailletCert227B2.B2 ++ (MailletCert227B3.B3 ++ (MailletCert227B4.B4 ++ (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7)))))))

theorem A_def : A = (rng 1 113).map (fun t => rowA (226 + 1) t (rng 1 113)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 113 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 113 B A = sid 151833035410092808977542134880724131012570 113 :=
  CertSplit2.cert_suffix 113 16 (sid 151833035410092808977542134880724131012570 113) MailletCert227D.A MailletCert227B0.B0 (MailletCert227B1.B1 ++ (MailletCert227B2.B2 ++ (MailletCert227B3.B3 ++ (MailletCert227B4.B4 ++ (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7))))))) MailletCert227B0.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113)) MailletCert227D.A MailletCert227B1.B1 (MailletCert227B2.B2 ++ (MailletCert227B3.B3 ++ (MailletCert227B4.B4 ++ (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7)))))) MailletCert227B1.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113))) MailletCert227D.A MailletCert227B2.B2 (MailletCert227B3.B3 ++ (MailletCert227B4.B4 ++ (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7))))) MailletCert227B2.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113)))) MailletCert227D.A MailletCert227B3.B3 (MailletCert227B4.B4 ++ (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7)))) MailletCert227B3.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113))))) MailletCert227D.A MailletCert227B4.B4 (MailletCert227B5.B5 ++ (MailletCert227B6.B6 ++ (MailletCert227B7.B7))) MailletCert227B4.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113)))))) MailletCert227D.A MailletCert227B5.B5 (MailletCert227B6.B6 ++ (MailletCert227B7.B7)) MailletCert227B5.blk
    (CertSplit2.cert_suffix 113 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113))))))) MailletCert227D.A MailletCert227B6.B6 (MailletCert227B7.B7) MailletCert227B6.blk
    (CertSplit2.cert_last 113 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 151833035410092808977542134880724131012570 113)))))))) MailletCert227D.A MailletCert227B7.B7 MailletCert227B7.blk rfl)))))))

theorem d_ne : (151833035410092808977542134880724131012570 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 113 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 113) (h0 : mv A g = zeros 113) : g = zeros 113 :=
  kernel_zero 113 151833035410092808977542134880724131012570 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 226 113 = true := rfl

/-- **Balanced ⇒ pairs for p = 227.** A list with entries in (0, 227) that is balanced for 1 ≤ t ≤ 113
    has as many copies of x as of 227 − x for every 1 ≤ x ≤ 113 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 227)
    (hb : ∀ t, 1 ≤ t → t < 1 + 113 → tsum 227 t c + tsum 227 t c = c.length * 227) :
    (rng 1 113).all (fun x => Nat.beq (cnt x c) (cnt (227 - x) c)) = true :=
  pairs_of_bal 226 113 151833035410092808977542134880724131012570 d_ne A B len cert A_def delta c hr hb

end MailletCert227

#print axioms MailletCert227.A_def
#print axioms MailletCert227.len
#print axioms MailletCert227.cert
#print axioms MailletCert227.d_ne
#print axioms MailletCert227.kernel
#print axioms MailletCert227.delta
#print axioms MailletCert227.pairs
