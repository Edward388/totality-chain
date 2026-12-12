/-
  hodge/MailletCert373.lean — T41 (goals G849b, G849c, G849g): for p = 373 the 186 × 186 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 186) is invertible over ℚ: an integer matrix B (assembled from 12 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 373) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert373B0
import hodge.MailletCert373B1
import hodge.MailletCert373B2
import hodge.MailletCert373B3
import hodge.MailletCert373B4
import hodge.MailletCert373B5
import hodge.MailletCert373B6
import hodge.MailletCert373B7
import hodge.MailletCert373B8
import hodge.MailletCert373B9
import hodge.MailletCert373B10
import hodge.MailletCert373B11

set_option maxHeartbeats 0

namespace MailletCert373
open MailletLin MailletBridge

def A : List (List Int) := MailletCert373D.A
def B : List (List Int) := MailletCert373B0.B0 ++ (MailletCert373B1.B1 ++ (MailletCert373B2.B2 ++ (MailletCert373B3.B3 ++ (MailletCert373B4.B4 ++ (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11)))))))))))

theorem A_def : A = (rng 1 186).map (fun t => rowA (372 + 1) t (rng 1 186)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 186 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 186 B A = sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186 :=
  CertSplit2.cert_suffix 186 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186) MailletCert373D.A MailletCert373B0.B0 (MailletCert373B1.B1 ++ (MailletCert373B2.B2 ++ (MailletCert373B3.B3 ++ (MailletCert373B4.B4 ++ (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11))))))))))) MailletCert373B0.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)) MailletCert373D.A MailletCert373B1.B1 (MailletCert373B2.B2 ++ (MailletCert373B3.B3 ++ (MailletCert373B4.B4 ++ (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11)))))))))) MailletCert373B1.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186))) MailletCert373D.A MailletCert373B2.B2 (MailletCert373B3.B3 ++ (MailletCert373B4.B4 ++ (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11))))))))) MailletCert373B2.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)))) MailletCert373D.A MailletCert373B3.B3 (MailletCert373B4.B4 ++ (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11)))))))) MailletCert373B3.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186))))) MailletCert373D.A MailletCert373B4.B4 (MailletCert373B5.B5 ++ (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11))))))) MailletCert373B4.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)))))) MailletCert373D.A MailletCert373B5.B5 (MailletCert373B6.B6 ++ (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11)))))) MailletCert373B5.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186))))))) MailletCert373D.A MailletCert373B6.B6 (MailletCert373B7.B7 ++ (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11))))) MailletCert373B6.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)))))))) MailletCert373D.A MailletCert373B7.B7 (MailletCert373B8.B8 ++ (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11)))) MailletCert373B7.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186))))))))) MailletCert373D.A MailletCert373B8.B8 (MailletCert373B9.B9 ++ (MailletCert373B10.B10 ++ (MailletCert373B11.B11))) MailletCert373B8.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)))))))))) MailletCert373D.A MailletCert373B9.B9 (MailletCert373B10.B10 ++ (MailletCert373B11.B11)) MailletCert373B9.blk
    (CertSplit2.cert_suffix 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186))))))))))) MailletCert373D.A MailletCert373B10.B10 (MailletCert373B11.B11) MailletCert373B10.blk
    (CertSplit2.cert_last 186 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 186)))))))))))) MailletCert373D.A MailletCert373B11.B11 MailletCert373B11.blk rfl)))))))))))

theorem d_ne : (190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 186 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 186) (h0 : mv A g = zeros 186) : g = zeros 186 :=
  kernel_zero 186 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 372 186 = true := rfl

/-- **Balanced ⇒ pairs for p = 373.** A list with entries in (0, 373) that is balanced for 1 ≤ t ≤ 186
    has as many copies of x as of 373 − x for every 1 ≤ x ≤ 186 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 373)
    (hb : ∀ t, 1 ≤ t → t < 1 + 186 → tsum 373 t c + tsum 373 t c = c.length * 373) :
    (rng 1 186).all (fun x => Nat.beq (cnt x c) (cnt (373 - x) c)) = true :=
  pairs_of_bal 372 186 190661383868498255870706440459288411377860158958704184976283753061718962131590162101585591101380 d_ne A B len cert A_def delta c hr hb

end MailletCert373

#print axioms MailletCert373.A_def
#print axioms MailletCert373.len
#print axioms MailletCert373.cert
#print axioms MailletCert373.d_ne
#print axioms MailletCert373.kernel
#print axioms MailletCert373.delta
#print axioms MailletCert373.pairs
