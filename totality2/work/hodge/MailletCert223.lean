/-
  hodge/MailletCert223.lean — T41 (goals G849b, G849c, G849g): for p = 223 the 111 × 111 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 111) is invertible over ℚ: an integer matrix B (assembled from 7 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 96816079896080516419792828730964121979851047898 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 223) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert223B0
import hodge.MailletCert223B1
import hodge.MailletCert223B2
import hodge.MailletCert223B3
import hodge.MailletCert223B4
import hodge.MailletCert223B5
import hodge.MailletCert223B6

set_option maxHeartbeats 0

namespace MailletCert223
open MailletLin MailletBridge

def A : List (List Int) := MailletCert223D.A
def B : List (List Int) := MailletCert223B0.B0 ++ (MailletCert223B1.B1 ++ (MailletCert223B2.B2 ++ (MailletCert223B3.B3 ++ (MailletCert223B4.B4 ++ (MailletCert223B5.B5 ++ (MailletCert223B6.B6))))))

theorem A_def : A = (rng 1 111).map (fun t => rowA (222 + 1) t (rng 1 111)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 111 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 111 B A = sid 96816079896080516419792828730964121979851047898 111 :=
  CertSplit2.cert_suffix 111 16 (sid 96816079896080516419792828730964121979851047898 111) MailletCert223D.A MailletCert223B0.B0 (MailletCert223B1.B1 ++ (MailletCert223B2.B2 ++ (MailletCert223B3.B3 ++ (MailletCert223B4.B4 ++ (MailletCert223B5.B5 ++ (MailletCert223B6.B6)))))) MailletCert223B0.blk
    (CertSplit2.cert_suffix 111 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111)) MailletCert223D.A MailletCert223B1.B1 (MailletCert223B2.B2 ++ (MailletCert223B3.B3 ++ (MailletCert223B4.B4 ++ (MailletCert223B5.B5 ++ (MailletCert223B6.B6))))) MailletCert223B1.blk
    (CertSplit2.cert_suffix 111 16 (List.drop 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111))) MailletCert223D.A MailletCert223B2.B2 (MailletCert223B3.B3 ++ (MailletCert223B4.B4 ++ (MailletCert223B5.B5 ++ (MailletCert223B6.B6)))) MailletCert223B2.blk
    (CertSplit2.cert_suffix 111 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111)))) MailletCert223D.A MailletCert223B3.B3 (MailletCert223B4.B4 ++ (MailletCert223B5.B5 ++ (MailletCert223B6.B6))) MailletCert223B3.blk
    (CertSplit2.cert_suffix 111 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111))))) MailletCert223D.A MailletCert223B4.B4 (MailletCert223B5.B5 ++ (MailletCert223B6.B6)) MailletCert223B4.blk
    (CertSplit2.cert_suffix 111 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111)))))) MailletCert223D.A MailletCert223B5.B5 (MailletCert223B6.B6) MailletCert223B5.blk
    (CertSplit2.cert_last 111 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 96816079896080516419792828730964121979851047898 111))))))) MailletCert223D.A MailletCert223B6.B6 MailletCert223B6.blk rfl))))))

theorem d_ne : (96816079896080516419792828730964121979851047898 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 111 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 111) (h0 : mv A g = zeros 111) : g = zeros 111 :=
  kernel_zero 111 96816079896080516419792828730964121979851047898 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 222 111 = true := rfl

/-- **Balanced ⇒ pairs for p = 223.** A list with entries in (0, 223) that is balanced for 1 ≤ t ≤ 111
    has as many copies of x as of 223 − x for every 1 ≤ x ≤ 111 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 223)
    (hb : ∀ t, 1 ≤ t → t < 1 + 111 → tsum 223 t c + tsum 223 t c = c.length * 223) :
    (rng 1 111).all (fun x => Nat.beq (cnt x c) (cnt (223 - x) c)) = true :=
  pairs_of_bal 222 111 96816079896080516419792828730964121979851047898 d_ne A B len cert A_def delta c hr hb

end MailletCert223

#print axioms MailletCert223.A_def
#print axioms MailletCert223.len
#print axioms MailletCert223.cert
#print axioms MailletCert223.d_ne
#print axioms MailletCert223.kernel
#print axioms MailletCert223.delta
#print axioms MailletCert223.pairs
