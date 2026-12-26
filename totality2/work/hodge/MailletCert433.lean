/-
  hodge/MailletCert433.lean — T41 (goals G849b, G849c, G849g): for p = 433 the 216 × 216 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 216) is invertible over ℚ: an integer matrix B (assembled from 14 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 433) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert433B0
import hodge.MailletCert433B1
import hodge.MailletCert433B2
import hodge.MailletCert433B3
import hodge.MailletCert433B4
import hodge.MailletCert433B5
import hodge.MailletCert433B6
import hodge.MailletCert433B7
import hodge.MailletCert433B8
import hodge.MailletCert433B9
import hodge.MailletCert433B10
import hodge.MailletCert433B11
import hodge.MailletCert433B12
import hodge.MailletCert433B13

set_option maxHeartbeats 0

namespace MailletCert433
open MailletLin MailletBridge

def A : List (List Int) := MailletCert433D.A
def B : List (List Int) := MailletCert433B0.B0 ++ (MailletCert433B1.B1 ++ (MailletCert433B2.B2 ++ (MailletCert433B3.B3 ++ (MailletCert433B4.B4 ++ (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))))))))))))

theorem A_def : A = (rng 1 216).map (fun t => rowA (432 + 1) t (rng 1 216)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 216 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 216 B A = sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216 :=
  CertSplit2.cert_suffix 216 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216) MailletCert433D.A MailletCert433B0.B0 (MailletCert433B1.B1 ++ (MailletCert433B2.B2 ++ (MailletCert433B3.B3 ++ (MailletCert433B4.B4 ++ (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))))))))))))) MailletCert433B0.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)) MailletCert433D.A MailletCert433B1.B1 (MailletCert433B2.B2 ++ (MailletCert433B3.B3 ++ (MailletCert433B4.B4 ++ (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))))))))))) MailletCert433B1.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))) MailletCert433D.A MailletCert433B2.B2 (MailletCert433B3.B3 ++ (MailletCert433B4.B4 ++ (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))))))))))) MailletCert433B2.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))) MailletCert433D.A MailletCert433B3.B3 (MailletCert433B4.B4 ++ (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))))))))) MailletCert433B3.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))))) MailletCert433D.A MailletCert433B4.B4 (MailletCert433B5.B5 ++ (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))))))))) MailletCert433B4.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))))) MailletCert433D.A MailletCert433B5.B5 (MailletCert433B6.B6 ++ (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))))))) MailletCert433B5.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))))))) MailletCert433D.A MailletCert433B6.B6 (MailletCert433B7.B7 ++ (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))))))) MailletCert433B6.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))))))) MailletCert433D.A MailletCert433B7.B7 (MailletCert433B8.B8 ++ (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))))) MailletCert433B7.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))))))))) MailletCert433D.A MailletCert433B8.B8 (MailletCert433B9.B9 ++ (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))))) MailletCert433B8.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))))))))) MailletCert433D.A MailletCert433B9.B9 (MailletCert433B10.B10 ++ (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13)))) MailletCert433B9.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))))))))))) MailletCert433D.A MailletCert433B10.B10 (MailletCert433B11.B11 ++ (MailletCert433B12.B12 ++ (MailletCert433B13.B13))) MailletCert433B10.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))))))))))) MailletCert433D.A MailletCert433B11.B11 (MailletCert433B12.B12 ++ (MailletCert433B13.B13)) MailletCert433B11.blk
    (CertSplit2.cert_suffix 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216))))))))))))) MailletCert433D.A MailletCert433B12.B12 (MailletCert433B13.B13) MailletCert433B12.blk
    (CertSplit2.cert_last 216 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 216)))))))))))))) MailletCert433D.A MailletCert433B13.B13 MailletCert433B13.blk rfl)))))))))))))

theorem d_ne : (17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 216 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 216) (h0 : mv A g = zeros 216) : g = zeros 216 :=
  kernel_zero 216 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 432 216 = true := rfl

/-- **Balanced ⇒ pairs for p = 433.** A list with entries in (0, 433) that is balanced for 1 ≤ t ≤ 216
    has as many copies of x as of 433 − x for every 1 ≤ x ≤ 216 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 433)
    (hb : ∀ t, 1 ≤ t → t < 1 + 216 → tsum 433 t c + tsum 433 t c = c.length * 433) :
    (rng 1 216).all (fun x => Nat.beq (cnt x c) (cnt (433 - x) c)) = true :=
  pairs_of_bal 432 216 17337046618609756853481254954104161550414816403492430790715025941313076187573677914067392690922759625014644221406722786 d_ne A B len cert A_def delta c hr hb

end MailletCert433

#print axioms MailletCert433.A_def
#print axioms MailletCert433.len
#print axioms MailletCert433.cert
#print axioms MailletCert433.d_ne
#print axioms MailletCert433.kernel
#print axioms MailletCert433.delta
#print axioms MailletCert433.pairs
