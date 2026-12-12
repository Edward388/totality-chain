/-
  hodge/MailletCert283.lean — T41 (goals G849b, G849c, G849g): for p = 283 the 141 × 141 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 141) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 642191373416913917312763083946249884855825392492682518308317561286 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 283) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert283B0
import hodge.MailletCert283B1
import hodge.MailletCert283B2
import hodge.MailletCert283B3
import hodge.MailletCert283B4
import hodge.MailletCert283B5
import hodge.MailletCert283B6
import hodge.MailletCert283B7
import hodge.MailletCert283B8

set_option maxHeartbeats 0

namespace MailletCert283
open MailletLin MailletBridge

def A : List (List Int) := MailletCert283D.A
def B : List (List Int) := MailletCert283B0.B0 ++ (MailletCert283B1.B1 ++ (MailletCert283B2.B2 ++ (MailletCert283B3.B3 ++ (MailletCert283B4.B4 ++ (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8))))))))

theorem A_def : A = (rng 1 141).map (fun t => rowA (282 + 1) t (rng 1 141)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 141 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 141 B A = sid 642191373416913917312763083946249884855825392492682518308317561286 141 :=
  CertSplit2.cert_suffix 141 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141) MailletCert283D.A MailletCert283B0.B0 (MailletCert283B1.B1 ++ (MailletCert283B2.B2 ++ (MailletCert283B3.B3 ++ (MailletCert283B4.B4 ++ (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8)))))))) MailletCert283B0.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141)) MailletCert283D.A MailletCert283B1.B1 (MailletCert283B2.B2 ++ (MailletCert283B3.B3 ++ (MailletCert283B4.B4 ++ (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8))))))) MailletCert283B1.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141))) MailletCert283D.A MailletCert283B2.B2 (MailletCert283B3.B3 ++ (MailletCert283B4.B4 ++ (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8)))))) MailletCert283B2.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141)))) MailletCert283D.A MailletCert283B3.B3 (MailletCert283B4.B4 ++ (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8))))) MailletCert283B3.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141))))) MailletCert283D.A MailletCert283B4.B4 (MailletCert283B5.B5 ++ (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8)))) MailletCert283B4.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141)))))) MailletCert283D.A MailletCert283B5.B5 (MailletCert283B6.B6 ++ (MailletCert283B7.B7 ++ (MailletCert283B8.B8))) MailletCert283B5.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141))))))) MailletCert283D.A MailletCert283B6.B6 (MailletCert283B7.B7 ++ (MailletCert283B8.B8)) MailletCert283B6.blk
    (CertSplit2.cert_suffix 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141)))))))) MailletCert283D.A MailletCert283B7.B7 (MailletCert283B8.B8) MailletCert283B7.blk
    (CertSplit2.cert_last 141 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 642191373416913917312763083946249884855825392492682518308317561286 141))))))))) MailletCert283D.A MailletCert283B8.B8 MailletCert283B8.blk rfl))))))))

theorem d_ne : (642191373416913917312763083946249884855825392492682518308317561286 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 141 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 141) (h0 : mv A g = zeros 141) : g = zeros 141 :=
  kernel_zero 141 642191373416913917312763083946249884855825392492682518308317561286 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 282 141 = true := rfl

/-- **Balanced ⇒ pairs for p = 283.** A list with entries in (0, 283) that is balanced for 1 ≤ t ≤ 141
    has as many copies of x as of 283 − x for every 1 ≤ x ≤ 141 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 283)
    (hb : ∀ t, 1 ≤ t → t < 1 + 141 → tsum 283 t c + tsum 283 t c = c.length * 283) :
    (rng 1 141).all (fun x => Nat.beq (cnt x c) (cnt (283 - x) c)) = true :=
  pairs_of_bal 282 141 642191373416913917312763083946249884855825392492682518308317561286 d_ne A B len cert A_def delta c hr hb

end MailletCert283

#print axioms MailletCert283.A_def
#print axioms MailletCert283.len
#print axioms MailletCert283.cert
#print axioms MailletCert283.d_ne
#print axioms MailletCert283.kernel
#print axioms MailletCert283.delta
#print axioms MailletCert283.pairs
