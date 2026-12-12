/-
  hodge/MailletCert293.lean — T41 (goals G849b, G849c, G849g): for p = 293 the 146 × 146 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 146) is invertible over ℚ: an integer matrix B (assembled from 10 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 519769020418370744743537463198300279349177995313679957473851946299718 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 293) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert293B0
import hodge.MailletCert293B1
import hodge.MailletCert293B2
import hodge.MailletCert293B3
import hodge.MailletCert293B4
import hodge.MailletCert293B5
import hodge.MailletCert293B6
import hodge.MailletCert293B7
import hodge.MailletCert293B8
import hodge.MailletCert293B9

set_option maxHeartbeats 0

namespace MailletCert293
open MailletLin MailletBridge

def A : List (List Int) := MailletCert293D.A
def B : List (List Int) := MailletCert293B0.B0 ++ (MailletCert293B1.B1 ++ (MailletCert293B2.B2 ++ (MailletCert293B3.B3 ++ (MailletCert293B4.B4 ++ (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9)))))))))

theorem A_def : A = (rng 1 146).map (fun t => rowA (292 + 1) t (rng 1 146)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 146 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 146 B A = sid 519769020418370744743537463198300279349177995313679957473851946299718 146 :=
  CertSplit2.cert_suffix 146 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146) MailletCert293D.A MailletCert293B0.B0 (MailletCert293B1.B1 ++ (MailletCert293B2.B2 ++ (MailletCert293B3.B3 ++ (MailletCert293B4.B4 ++ (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9))))))))) MailletCert293B0.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146)) MailletCert293D.A MailletCert293B1.B1 (MailletCert293B2.B2 ++ (MailletCert293B3.B3 ++ (MailletCert293B4.B4 ++ (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9)))))))) MailletCert293B1.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146))) MailletCert293D.A MailletCert293B2.B2 (MailletCert293B3.B3 ++ (MailletCert293B4.B4 ++ (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9))))))) MailletCert293B2.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146)))) MailletCert293D.A MailletCert293B3.B3 (MailletCert293B4.B4 ++ (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9)))))) MailletCert293B3.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146))))) MailletCert293D.A MailletCert293B4.B4 (MailletCert293B5.B5 ++ (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9))))) MailletCert293B4.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146)))))) MailletCert293D.A MailletCert293B5.B5 (MailletCert293B6.B6 ++ (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9)))) MailletCert293B5.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146))))))) MailletCert293D.A MailletCert293B6.B6 (MailletCert293B7.B7 ++ (MailletCert293B8.B8 ++ (MailletCert293B9.B9))) MailletCert293B6.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146)))))))) MailletCert293D.A MailletCert293B7.B7 (MailletCert293B8.B8 ++ (MailletCert293B9.B9)) MailletCert293B7.blk
    (CertSplit2.cert_suffix 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146))))))))) MailletCert293D.A MailletCert293B8.B8 (MailletCert293B9.B9) MailletCert293B8.blk
    (CertSplit2.cert_last 146 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 519769020418370744743537463198300279349177995313679957473851946299718 146)))))))))) MailletCert293D.A MailletCert293B9.B9 MailletCert293B9.blk rfl)))))))))

theorem d_ne : (519769020418370744743537463198300279349177995313679957473851946299718 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 146 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 146) (h0 : mv A g = zeros 146) : g = zeros 146 :=
  kernel_zero 146 519769020418370744743537463198300279349177995313679957473851946299718 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 292 146 = true := rfl

/-- **Balanced ⇒ pairs for p = 293.** A list with entries in (0, 293) that is balanced for 1 ≤ t ≤ 146
    has as many copies of x as of 293 − x for every 1 ≤ x ≤ 146 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 293)
    (hb : ∀ t, 1 ≤ t → t < 1 + 146 → tsum 293 t c + tsum 293 t c = c.length * 293) :
    (rng 1 146).all (fun x => Nat.beq (cnt x c) (cnt (293 - x) c)) = true :=
  pairs_of_bal 292 146 519769020418370744743537463198300279349177995313679957473851946299718 d_ne A B len cert A_def delta c hr hb

end MailletCert293

#print axioms MailletCert293.A_def
#print axioms MailletCert293.len
#print axioms MailletCert293.cert
#print axioms MailletCert293.d_ne
#print axioms MailletCert293.kernel
#print axioms MailletCert293.delta
#print axioms MailletCert293.pairs
