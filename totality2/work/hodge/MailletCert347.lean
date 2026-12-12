/-
  hodge/MailletCert347.lean — T41 (goals G849b, G849c, G849g): for p = 347 the 173 × 173 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 173) is invertible over ℚ: an integer matrix B (assembled from 11 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 347) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert347B0
import hodge.MailletCert347B1
import hodge.MailletCert347B2
import hodge.MailletCert347B3
import hodge.MailletCert347B4
import hodge.MailletCert347B5
import hodge.MailletCert347B6
import hodge.MailletCert347B7
import hodge.MailletCert347B8
import hodge.MailletCert347B9
import hodge.MailletCert347B10

set_option maxHeartbeats 0

namespace MailletCert347
open MailletLin MailletBridge

def A : List (List Int) := MailletCert347D.A
def B : List (List Int) := MailletCert347B0.B0 ++ (MailletCert347B1.B1 ++ (MailletCert347B2.B2 ++ (MailletCert347B3.B3 ++ (MailletCert347B4.B4 ++ (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10))))))))))

theorem A_def : A = (rng 1 173).map (fun t => rowA (346 + 1) t (rng 1 173)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 173 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 173 B A = sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173 :=
  CertSplit2.cert_suffix 173 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173) MailletCert347D.A MailletCert347B0.B0 (MailletCert347B1.B1 ++ (MailletCert347B2.B2 ++ (MailletCert347B3.B3 ++ (MailletCert347B4.B4 ++ (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10)))))))))) MailletCert347B0.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173)) MailletCert347D.A MailletCert347B1.B1 (MailletCert347B2.B2 ++ (MailletCert347B3.B3 ++ (MailletCert347B4.B4 ++ (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10))))))))) MailletCert347B1.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173))) MailletCert347D.A MailletCert347B2.B2 (MailletCert347B3.B3 ++ (MailletCert347B4.B4 ++ (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10)))))))) MailletCert347B2.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173)))) MailletCert347D.A MailletCert347B3.B3 (MailletCert347B4.B4 ++ (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10))))))) MailletCert347B3.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173))))) MailletCert347D.A MailletCert347B4.B4 (MailletCert347B5.B5 ++ (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10)))))) MailletCert347B4.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173)))))) MailletCert347D.A MailletCert347B5.B5 (MailletCert347B6.B6 ++ (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10))))) MailletCert347B5.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173))))))) MailletCert347D.A MailletCert347B6.B6 (MailletCert347B7.B7 ++ (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10)))) MailletCert347B6.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173)))))))) MailletCert347D.A MailletCert347B7.B7 (MailletCert347B8.B8 ++ (MailletCert347B9.B9 ++ (MailletCert347B10.B10))) MailletCert347B7.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173))))))))) MailletCert347D.A MailletCert347B8.B8 (MailletCert347B9.B9 ++ (MailletCert347B10.B10)) MailletCert347B8.blk
    (CertSplit2.cert_suffix 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173)))))))))) MailletCert347D.A MailletCert347B9.B9 (MailletCert347B10.B10) MailletCert347B9.blk
    (CertSplit2.cert_last 173 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 173))))))))))) MailletCert347D.A MailletCert347B10.B10 MailletCert347B10.blk rfl))))))))))

theorem d_ne : (2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 173 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 173) (h0 : mv A g = zeros 173) : g = zeros 173 :=
  kernel_zero 173 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 346 173 = true := rfl

/-- **Balanced ⇒ pairs for p = 347.** A list with entries in (0, 347) that is balanced for 1 ≤ t ≤ 173
    has as many copies of x as of 347 − x for every 1 ≤ x ≤ 173 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 347)
    (hb : ∀ t, 1 ≤ t → t < 1 + 173 → tsum 347 t c + tsum 347 t c = c.length * 347) :
    (rng 1 173).all (fun x => Nat.beq (cnt x c) (cnt (347 - x) c)) = true :=
  pairs_of_bal 346 173 2352896546794991510718393983275959584670928576579970971132909258813201453085736589433530 d_ne A B len cert A_def delta c hr hb

end MailletCert347

#print axioms MailletCert347.A_def
#print axioms MailletCert347.len
#print axioms MailletCert347.cert
#print axioms MailletCert347.d_ne
#print axioms MailletCert347.kernel
#print axioms MailletCert347.delta
#print axioms MailletCert347.pairs
