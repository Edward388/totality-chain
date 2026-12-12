/-
  hodge/MailletCert359.lean — T41 (goals G849b, G849c, G849g): for p = 359 the 179 × 179 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 179) is invertible over ℚ: an integer matrix B (assembled from 12 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 359) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert359B0
import hodge.MailletCert359B1
import hodge.MailletCert359B2
import hodge.MailletCert359B3
import hodge.MailletCert359B4
import hodge.MailletCert359B5
import hodge.MailletCert359B6
import hodge.MailletCert359B7
import hodge.MailletCert359B8
import hodge.MailletCert359B9
import hodge.MailletCert359B10
import hodge.MailletCert359B11

set_option maxHeartbeats 0

namespace MailletCert359
open MailletLin MailletBridge

def A : List (List Int) := MailletCert359D.A
def B : List (List Int) := MailletCert359B0.B0 ++ (MailletCert359B1.B1 ++ (MailletCert359B2.B2 ++ (MailletCert359B3.B3 ++ (MailletCert359B4.B4 ++ (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11)))))))))))

theorem A_def : A = (rng 1 179).map (fun t => rowA (358 + 1) t (rng 1 179)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 179 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 179 B A = sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179 :=
  CertSplit2.cert_suffix 179 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179) MailletCert359D.A MailletCert359B0.B0 (MailletCert359B1.B1 ++ (MailletCert359B2.B2 ++ (MailletCert359B3.B3 ++ (MailletCert359B4.B4 ++ (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11))))))))))) MailletCert359B0.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)) MailletCert359D.A MailletCert359B1.B1 (MailletCert359B2.B2 ++ (MailletCert359B3.B3 ++ (MailletCert359B4.B4 ++ (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11)))))))))) MailletCert359B1.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179))) MailletCert359D.A MailletCert359B2.B2 (MailletCert359B3.B3 ++ (MailletCert359B4.B4 ++ (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11))))))))) MailletCert359B2.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)))) MailletCert359D.A MailletCert359B3.B3 (MailletCert359B4.B4 ++ (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11)))))))) MailletCert359B3.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179))))) MailletCert359D.A MailletCert359B4.B4 (MailletCert359B5.B5 ++ (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11))))))) MailletCert359B4.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)))))) MailletCert359D.A MailletCert359B5.B5 (MailletCert359B6.B6 ++ (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11)))))) MailletCert359B5.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179))))))) MailletCert359D.A MailletCert359B6.B6 (MailletCert359B7.B7 ++ (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11))))) MailletCert359B6.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)))))))) MailletCert359D.A MailletCert359B7.B7 (MailletCert359B8.B8 ++ (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11)))) MailletCert359B7.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179))))))))) MailletCert359D.A MailletCert359B8.B8 (MailletCert359B9.B9 ++ (MailletCert359B10.B10 ++ (MailletCert359B11.B11))) MailletCert359B8.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)))))))))) MailletCert359D.A MailletCert359B9.B9 (MailletCert359B10.B10 ++ (MailletCert359B11.B11)) MailletCert359B9.blk
    (CertSplit2.cert_suffix 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179))))))))))) MailletCert359D.A MailletCert359B10.B10 (MailletCert359B11.B11) MailletCert359B10.blk
    (CertSplit2.cert_last 179 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 179)))))))))))) MailletCert359D.A MailletCert359B11.B11 MailletCert359B11.blk rfl)))))))))))

theorem d_ne : (38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 179 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 179) (h0 : mv A g = zeros 179) : g = zeros 179 :=
  kernel_zero 179 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 358 179 = true := rfl

/-- **Balanced ⇒ pairs for p = 359.** A list with entries in (0, 359) that is balanced for 1 ≤ t ≤ 179
    has as many copies of x as of 359 − x for every 1 ≤ x ≤ 179 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 359)
    (hb : ∀ t, 1 ≤ t → t < 1 + 179 → tsum 359 t c + tsum 359 t c = c.length * 359) :
    (rng 1 179).all (fun x => Nat.beq (cnt x c) (cnt (359 - x) c)) = true :=
  pairs_of_bal 358 179 38324234585165533539671591417116013241564086064882060805868025345919182403361070178169410658 d_ne A B len cert A_def delta c hr hb

end MailletCert359

#print axioms MailletCert359.A_def
#print axioms MailletCert359.len
#print axioms MailletCert359.cert
#print axioms MailletCert359.d_ne
#print axioms MailletCert359.kernel
#print axioms MailletCert359.delta
#print axioms MailletCert359.pairs
