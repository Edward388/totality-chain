/-
  lib/G61R3Final.lean — T46 shared library (G1421): **G61, r = 3, all n.**

  A ≥ 0 log-concave (Inner form), X_k = (k+1)(k+2) A_k (= 2 C(k+2,2) A_k), S = X ⋆ X:
    g61_r3       (n+2)(n+6) S_n S_(n+2) ≤ (n+1)(n+7) S_(n+1)²
    g61_r3_pos   the same for A > 0 with A_k A_(k+2) ≤ A_(k+1)²
    g61_r3_binom the same for X_k = C(k+2,2) A_k (LibG61R3Binom.SB)
    g61_r3_lc    C(n+6,5)² SB_n SB_(n+2) ≤ C(n+5,5) C(n+7,5) SB_(n+1)²
  (equivalently S_n / C(n+5,5) is log-concave). Even n: certificate certE (G61R3AllE), odd n: certO (G61R3AllO),
  combined by LibParityHalf.half_par and LibG61R3Main.g61_r3_of.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R3Main
import lib.G61R3AllE
import lib.G61R3AllO
import lib.LCSpread
import lib.G61R3Binom
import lib.BinomLCForm

namespace LibG61R3Final
open DetChain LibRing YMChain LibG61R3 LibG61R3Pt LibG61R3Main

variable {R : Type} (K : CRing R)

theorem g61_r3 (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) :=
  match LibParityHalf.half_par n with
  | ⟨k, Or.inl hn⟩ =>
    g61_r3_of K O h10 certE rhoE 408141599 A h0 hi n
      (fun i j hi' hj' => LibG61R3AllE.symQ_all K n k i j hn hi' hj')
      (fun x y hx hy => LibG61R3AllE.symU_all K n k x y hn hx hy)
  | ⟨k, Or.inr hn⟩ =>
    g61_r3_of K O h10 certO rhoO 4164684575759 A h0 hi n
      (fun i j hi' hj' => LibG61R3AllO.symQ_all K n k i j hn hi' hj')
      (fun x y hx hy => LibG61R3AllO.symU_all K n k x y hn hx hy)

/-- the same for A > 0 with A_k A_(k+2) ≤ A_(k+1)². -/
theorem g61_r3_pos (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (ha : ∀ k, YMChain.Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) :=
  g61_r3 K O h10 A (fun k => (ha k).1) (fun x t w => LibLCSpread.lc_inner K O A ha hla x t w) n

/-- binomial weights: X_k = C(k+2,2) A_k, SB = X ⋆ X; SB_n / C(n+5,5) is log-concave. -/
theorem g61_r3_binom (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 6))) (K.mul (LibG61R3Binom.SB K A n) (LibG61R3Binom.SB K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 7))) (K.mul (LibG61R3Binom.SB K A (n + 1)) (LibG61R3Binom.SB K A (n + 1)))) :=
  LibG61R3Binom.binom_of K O h10 A n (g61_r3 K O h10 A h0 hi n)

/-- C(n+5,5)-normalized product form for X_k = C(k+2,2) A_k: P5(n+1)² SB_n SB_(n+2) ≤ P5(n) P5(n+2) SB_(n+1)² (P5 k = 120 C(k+5,5)). -/
theorem g61_r3_c5 (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (LibG61R3Binom.P5 K (n + 1)) (LibG61R3Binom.P5 K (n + 1))) (K.mul (LibG61R3Binom.SB K A n) (LibG61R3Binom.SB K A (n + 2))))
      (K.mul (K.mul (LibG61R3Binom.P5 K n) (LibG61R3Binom.P5 K (n + 2))) (K.mul (LibG61R3Binom.SB K A (n + 1)) (LibG61R3Binom.SB K A (n + 1)))) :=
  LibG61R3Binom.c5_form K O (LibG61R3Binom.SB K A) n (g61_r3_binom K O h10 A h0 hi n)

/-- binomial-normalized form: C(n+6,5)² SB_n SB_(n+2) ≤ C(n+5,5) C(n+7,5) SB_(n+1)² (SB_n / C(n+5,5) log-concave). -/
theorem g61_r3_lc (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (castN K (LibBinom.C (4 + 1 + n + 1) 5)) (castN K (LibBinom.C (4 + 1 + n + 1) 5))) (K.mul (LibG61R3Binom.SB K A n) (LibG61R3Binom.SB K A (n + 2))))
      (K.mul (K.mul (castN K (LibBinom.C (4 + 1 + n) 5)) (castN K (LibBinom.C (4 + 1 + n + 2) 5))) (K.mul (LibG61R3Binom.SB K A (n + 1)) (LibG61R3Binom.SB K A (n + 1)))) := by
  have h := g61_r3_binom K O h10 A h0 hi n
  rw [show n + 6 = 4 + 1 + n + 1 by lib_nat, show n + 7 = 4 + 1 + n + 2 by lib_nat] at h
  exact LibBinomLCForm.lc_binom K O h10 (LibG61R3Binom.SB K A) 4 n h

end LibG61R3Final

#print axioms LibG61R3Final.g61_r3
#print axioms LibG61R3Final.g61_r3_pos
#print axioms LibG61R3Final.g61_r3_binom
#print axioms LibG61R3Final.g61_r3_c5
#print axioms LibG61R3Final.g61_r3_lc
