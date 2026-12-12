/-
  hodge/MailletCert383.lean — T41 (goals G849b, G849c, G849g): for p = 383 the 191 × 191 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 191) is invertible over ℚ: an integer matrix B (assembled from 12 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 383) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert383B0
import hodge.MailletCert383B1
import hodge.MailletCert383B2
import hodge.MailletCert383B3
import hodge.MailletCert383B4
import hodge.MailletCert383B5
import hodge.MailletCert383B6
import hodge.MailletCert383B7
import hodge.MailletCert383B8
import hodge.MailletCert383B9
import hodge.MailletCert383B10
import hodge.MailletCert383B11

set_option maxHeartbeats 0

namespace MailletCert383
open MailletLin MailletBridge

def A : List (List Int) := MailletCert383D.A
def B : List (List Int) := MailletCert383B0.B0 ++ (MailletCert383B1.B1 ++ (MailletCert383B2.B2 ++ (MailletCert383B3.B3 ++ (MailletCert383B4.B4 ++ (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11)))))))))))

theorem A_def : A = (rng 1 191).map (fun t => rowA (382 + 1) t (rng 1 191)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 191 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 191 B A = sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191 :=
  CertSplit2.cert_suffix 191 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191) MailletCert383D.A MailletCert383B0.B0 (MailletCert383B1.B1 ++ (MailletCert383B2.B2 ++ (MailletCert383B3.B3 ++ (MailletCert383B4.B4 ++ (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11))))))))))) MailletCert383B0.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)) MailletCert383D.A MailletCert383B1.B1 (MailletCert383B2.B2 ++ (MailletCert383B3.B3 ++ (MailletCert383B4.B4 ++ (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11)))))))))) MailletCert383B1.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191))) MailletCert383D.A MailletCert383B2.B2 (MailletCert383B3.B3 ++ (MailletCert383B4.B4 ++ (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11))))))))) MailletCert383B2.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)))) MailletCert383D.A MailletCert383B3.B3 (MailletCert383B4.B4 ++ (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11)))))))) MailletCert383B3.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191))))) MailletCert383D.A MailletCert383B4.B4 (MailletCert383B5.B5 ++ (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11))))))) MailletCert383B4.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)))))) MailletCert383D.A MailletCert383B5.B5 (MailletCert383B6.B6 ++ (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11)))))) MailletCert383B5.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191))))))) MailletCert383D.A MailletCert383B6.B6 (MailletCert383B7.B7 ++ (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11))))) MailletCert383B6.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)))))))) MailletCert383D.A MailletCert383B7.B7 (MailletCert383B8.B8 ++ (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11)))) MailletCert383B7.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191))))))))) MailletCert383D.A MailletCert383B8.B8 (MailletCert383B9.B9 ++ (MailletCert383B10.B10 ++ (MailletCert383B11.B11))) MailletCert383B8.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)))))))))) MailletCert383D.A MailletCert383B9.B9 (MailletCert383B10.B10 ++ (MailletCert383B11.B11)) MailletCert383B9.blk
    (CertSplit2.cert_suffix 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191))))))))))) MailletCert383D.A MailletCert383B10.B10 (MailletCert383B11.B11) MailletCert383B10.blk
    (CertSplit2.cert_last 191 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 191)))))))))))) MailletCert383D.A MailletCert383B11.B11 MailletCert383B11.blk rfl)))))))))))

theorem d_ne : (8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 191 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 191) (h0 : mv A g = zeros 191) : g = zeros 191 :=
  kernel_zero 191 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 382 191 = true := rfl

/-- **Balanced ⇒ pairs for p = 383.** A list with entries in (0, 383) that is balanced for 1 ≤ t ≤ 191
    has as many copies of x as of 383 − x for every 1 ≤ x ≤ 191 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 383)
    (hb : ∀ t, 1 ≤ t → t < 1 + 191 → tsum 383 t c + tsum 383 t c = c.length * 383) :
    (rng 1 191).all (fun x => Nat.beq (cnt x c) (cnt (383 - x) c)) = true :=
  pairs_of_bal 382 191 8549437510943094085510409796648906003509489338703169286626252717523811141123843106302667402207371654 d_ne A B len cert A_def delta c hr hb

end MailletCert383

#print axioms MailletCert383.A_def
#print axioms MailletCert383.len
#print axioms MailletCert383.cert
#print axioms MailletCert383.d_ne
#print axioms MailletCert383.kernel
#print axioms MailletCert383.delta
#print axioms MailletCert383.pairs
