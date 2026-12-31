/-
  hodge/MailletCert409.lean — T41 (goals G849b, G849c, G849g): for p = 409 the 204 × 204 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 204) is invertible over ℚ: an integer matrix B (assembled from 13 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 409) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert409B0
import hodge.MailletCert409B1
import hodge.MailletCert409B2
import hodge.MailletCert409B3
import hodge.MailletCert409B4
import hodge.MailletCert409B5
import hodge.MailletCert409B6
import hodge.MailletCert409B7
import hodge.MailletCert409B8
import hodge.MailletCert409B9
import hodge.MailletCert409B10
import hodge.MailletCert409B11
import hodge.MailletCert409B12

set_option maxHeartbeats 0

namespace MailletCert409
open MailletLin MailletBridge

def A : List (List Int) := MailletCert409D.A
def B : List (List Int) := MailletCert409B0.B0 ++ (MailletCert409B1.B1 ++ (MailletCert409B2.B2 ++ (MailletCert409B3.B3 ++ (MailletCert409B4.B4 ++ (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))))))))))))

theorem A_def : A = (rng 1 204).map (fun t => rowA (408 + 1) t (rng 1 204)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 204 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 204 B A = sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204 :=
  CertSplit2.cert_suffix 204 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204) MailletCert409D.A MailletCert409B0.B0 (MailletCert409B1.B1 ++ (MailletCert409B2.B2 ++ (MailletCert409B3.B3 ++ (MailletCert409B4.B4 ++ (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12)))))))))))) MailletCert409B0.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)) MailletCert409D.A MailletCert409B1.B1 (MailletCert409B2.B2 ++ (MailletCert409B3.B3 ++ (MailletCert409B4.B4 ++ (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))))))))))) MailletCert409B1.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))) MailletCert409D.A MailletCert409B2.B2 (MailletCert409B3.B3 ++ (MailletCert409B4.B4 ++ (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12)))))))))) MailletCert409B2.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)))) MailletCert409D.A MailletCert409B3.B3 (MailletCert409B4.B4 ++ (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))))))))) MailletCert409B3.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))))) MailletCert409D.A MailletCert409B4.B4 (MailletCert409B5.B5 ++ (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12)))))))) MailletCert409B4.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)))))) MailletCert409D.A MailletCert409B5.B5 (MailletCert409B6.B6 ++ (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))))))) MailletCert409B5.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))))))) MailletCert409D.A MailletCert409B6.B6 (MailletCert409B7.B7 ++ (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12)))))) MailletCert409B6.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)))))))) MailletCert409D.A MailletCert409B7.B7 (MailletCert409B8.B8 ++ (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))))) MailletCert409B7.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))))))))) MailletCert409D.A MailletCert409B8.B8 (MailletCert409B9.B9 ++ (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12)))) MailletCert409B8.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)))))))))) MailletCert409D.A MailletCert409B9.B9 (MailletCert409B10.B10 ++ (MailletCert409B11.B11 ++ (MailletCert409B12.B12))) MailletCert409B9.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))))))))))) MailletCert409D.A MailletCert409B10.B10 (MailletCert409B11.B11 ++ (MailletCert409B12.B12)) MailletCert409B10.blk
    (CertSplit2.cert_suffix 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204)))))))))))) MailletCert409D.A MailletCert409B11.B11 (MailletCert409B12.B12) MailletCert409B11.blk
    (CertSplit2.cert_last 204 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 204))))))))))))) MailletCert409D.A MailletCert409B12.B12 MailletCert409B12.blk rfl))))))))))))

theorem d_ne : (5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 204 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 204) (h0 : mv A g = zeros 204) : g = zeros 204 :=
  kernel_zero 204 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 408 204 = true := rfl

/-- **Balanced ⇒ pairs for p = 409.** A list with entries in (0, 409) that is balanced for 1 ≤ t ≤ 204
    has as many copies of x as of 409 − x for every 1 ≤ x ≤ 204 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 409)
    (hb : ∀ t, 1 ≤ t → t < 1 + 204 → tsum 409 t c + tsum 409 t c = c.length * 409) :
    (rng 1 204).all (fun x => Nat.beq (cnt x c) (cnt (409 - x) c)) = true :=
  pairs_of_bal 408 204 5922591861665503664989130963855096992869747520060622674826609555096831903700324918471160432793516777227183690 d_ne A B len cert A_def delta c hr hb

end MailletCert409

#print axioms MailletCert409.A_def
#print axioms MailletCert409.len
#print axioms MailletCert409.cert
#print axioms MailletCert409.d_ne
#print axioms MailletCert409.kernel
#print axioms MailletCert409.delta
#print axioms MailletCert409.pairs
