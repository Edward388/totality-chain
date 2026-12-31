/-
  lib/Phi27b.lean — T46 shared library (G1100c): ψ(x²) side of (x³;x³)² = φ(x⁹)ψ(x²) − x²φ(x)ψ(x¹⁸).

    relA   Σ_{i<3(W+1)} x^{2·tri(i+1)} = Σ_{|σ|≤W} (x³)^{σ(3σ+1)} + x²·Σ_{c<N} x^{18·tri(c+1)}     (ψ(x²) 3-dissected; tails vanish)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Phi27

namespace LibPhi27b
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibCl6Term LibPent2Term LibQBinom LibQuintProd LibPsi3 LibPhi27

variable {R : Type} (K : CRing R) (x : R) (r : Nat) (hP : ∀ e, r < e → pw K x e = K.zero)

theorem pw23 (c : Int) : pw K (pw K x 2) (3 * C1 c) = pw K (pw K x 3) (D0 c) := by
  rw [LibMacMahon.pw_pw, LibMacMahon.pw_pw, e_D0, show 2 * (3 * C1 c) = 3 * (2 * C1 c) by lib_nat]

include hP in
theorem relA (N W : Nat) (hN : r < N) (hNW : N ≤ W + 1) :
    sum (toSemi K) (fun i => pw K (pw K x 2) (tri (i + 1))) (rng (3 * (W + 1)))
      = K.add (zs K (fun s => pw K (pw K x 3) (D0 s)) W) (K.mul (pw K x 2) (S18 K x N)) := by
  rw [psi3 K (pw K x 2) (W + 1), zs_halves]
  -- the extra negative term c = W vanishes
  have hz : pw K (pw K x 2) (3 * C1 (- Int.ofNat (W + 1))) = K.zero := by
    rw [LibMacMahon.pw_pw]; apply hP
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hN (Nat.le_trans hNW (C1_neg_big W)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide)))
  rw [sum_rng_succ (toSemi K) (fun c => pw K (pw K x 2) (3 * C1 (- Int.ofNat (c + 1)))) W, hz]
  -- S18 tail
  have hS : sum (toSemi K) (fun c => pw K (pw K x 2) (9 * tri (c + 1))) (rng (W + 1)) = S18 K x N := by
    unfold S18
    rw [sum_ext (toSemi K) _ (fun c => pw K x (18 * tri (c + 1))) (fun c => by
      rw [LibMacMahon.pw_pw, show 2 * (9 * tri (c + 1)) = 18 * tri (c + 1) by lib_nat]) _]
    obtain ⟨t, ht⟩ := LibMacMahon.exists_add hNW
    rw [ht]
    refine LibQuintProd.sum_tail_zero K _ N t (fun j _ => hP _ ?_)
    have h1 : N + j ≤ tri (N + j + 1) := Nat.le_of_succ_le_succ (LibJacobiDiag.tri_ge (N + j + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hN (Nat.le_trans (Nat.le_add_right N j) h1)) (Nat.le_mul_of_pos_left _ (by decide))
  rw [hS]
  have hpos := sum_ext (toSemi K) (fun c => pw K (pw K x 2) (3 * C1 (Int.ofNat c))) (fun c => pw K (pw K x 3) (D0 (Int.ofNat c))) (fun c => pw23 K x _) (rng (W + 1))
  have hneg := sum_ext (toSemi K) (fun c => pw K (pw K x 2) (3 * C1 (- Int.ofNat (c + 1)))) (fun c => pw K (pw K x 3) (D0 (- Int.ofNat (c + 1)))) (fun c => pw23 K x _) (rng W)
  rw [hpos, hneg]
  show K.add (K.add _ (K.add _ K.zero)) _ = _
  lib_ring

include hP in
theorem suppS1 (V : Nat) (hV : r < V) : Supp K (fun m => pw K x (sqN (3 * m + 1))) V := fun i => ⟨by
    show pw K x (sqN (3 * Int.ofNat (V + 1 + i) + 1)) = K.zero
    apply hP
    exact Nat.lt_of_lt_of_le hV (Nat.le_trans (by rw [show 3 * (V + 1 + i) + 1 = V + (2 * V + 3 * i + 4) by lib_nat]; exact Nat.le_add_right _ _) (LibQuintRegroup.le_sq' _)),
  by
    show pw K x (sqN (3 * - Int.ofNat (V + 1 + i) + 1)) = K.zero
    apply hP
    rw [show 3 * - Int.ofNat (V + 1 + i) + 1 = - Int.ofNat (3 * (V + i) + 2) by
      show 3 * -(Int.ofNat V + 1 + Int.ofNat i) + 1 = -(3 * (Int.ofNat V + Int.ofNat i) + 2); lib_int, LibQuintSplit.sqN_negOfNat]
    exact Nat.lt_of_lt_of_le hV (Nat.le_trans (by rw [show 3 * (V + i) + 2 = V + (2 * V + 3 * i + 2) by lib_nat]; exact Nat.le_add_right _ _) (LibQuintRegroup.le_sq' _))⟩

end LibPhi27b

namespace LibPhi27b
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibCl6Term LibPent2Term LibQBinom LibQuintProd LibPsi3 LibPhi27
  LibTPoly LibTPChar LibQPoch LibPentSq LibDissect3

variable {R : Type} (K : CRing R)

/-- **(x³;x³)² = φ(x⁹)ψ(x²) − x²φ(x)ψ(x¹⁸)**, truncated in R[x]/(x^{r+1}), any commutative ring. -/
theorem cubic27 (r : Nat) (h1 : 1 ≤ r) :
    (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) ((r + r + 1) + (r + r + 1) + (r + r + 1)))
      (qp (tpR K r) (pw (tpR K r) (X K r) 3) ((r + r + 1) + (r + r + 1) + (r + r + 1)))
    = (tpR K r).add
        ((tpR K r).mul (zs (tpR K r) (fun d => pw (tpR K r) (pw (tpR K r) (X K r) 3) (3 * sqN d)) (r + r + 1))
          (sum (toSemi (tpR K r)) (fun i => pw (tpR K r) (pw (tpR K r) (X K r) 2) (tri (i + 1))) (rng (3 * ((r + r + 1) + (r + r + 1) + 1)))))
        ((tpR K r).neg ((tpR K r).mul (pw (tpR K r) (X K r) 2)
          ((tpR K r).mul (zs (tpR K r) (fun k => pw (tpR K r) (X K r) (sqN k)) (3 * (r + r + 1))) (S18 (tpR K r) (X K r) (r + r + 1))))) := by
  have hP : ∀ e, r < e → pw (tpR K r) (X K r) e = (tpR K r).zero := fun e he => X_pow_high K r e he
  have hY : pw (tpR K r) (pw (tpR K r) (X K r) 3) (r + 1) = (tpR K r).zero := by
    rw [LibMacMahon.pw_pw]; exact hP _ (by rw [show 3 * (r + 1) = r + (r + r + 3) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  have hN : r < r + r + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show r + r + 1 = (r + 1) + r by lib_nat]; exact Nat.le_add_right _ _)
  rw [pent_sq K r r (pw (tpR K r) (X K r) 3) hY h1]
  have htri : r + r + 1 ≤ tri (r + r + 1 + 1) := Nat.le_of_succ_le_succ (LibJacobiDiag.tri_ge (r + r + 1 + 1))
  have h18 : tri (r + r + 1 + 1) ≤ 18 * tri (r + r + 1 + 1) := Nat.le_mul_of_pos_left (tri (r + r + 1 + 1)) (show 0 < 18 by decide)
  have hD := relD (tpR K r) (X K r) (r + r + 1) (hP _ (Nat.lt_of_lt_of_le hN (Nat.le_trans htri h18)))
  have hC := relC (tpR K r) (X K r) r hP (r + r + 1 + r + r) (Nat.lt_of_lt_of_le hN (by rw [show r + r + 1 + r + r = (r + r + 1) + (r + r) by lib_nat]; exact Nat.le_add_right _ _))
  rw [show r + r + 1 + r + r + 1 = (r + r + 1) + (r + r + 1) by lib_nat] at hC
  have hS1 : zs (tpR K r) (fun m => pw (tpR K r) (X K r) (sqN (3 * m + 1))) ((r + r + 1) + (r + r + 1))
      = zs (tpR K r) (fun m => pw (tpR K r) (X K r) (sqN (3 * m + 1))) (r + r + 1) :=
    zs_extend (tpR K r) _ (r + r + 1) (r + r + 1) (suppS1 (tpR K r) (X K r) r hP (r + r + 1) hN)
  rw [hS1] at hC
  have hA := relA (tpR K r) (X K r) r hP (r + r + 1) ((r + r + 1) + (r + r + 1)) hN (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have hPhi := phi_dissect3 (tpR K r) (X K r) r (r + r) hP (by
    rw [show 3 * (r + r) = r + (r + r + r + r + r) by lib_nat]; exact Nat.lt_add_of_pos_right (by
      cases r with
      | zero => exact absurd h1 (by decide)
      | succ r' => exact Nat.succ_pos _))
  rw [show r + r + 1 = (r + r) + 1 from rfl] at hA ⊢
  rw [hA, hPhi, hD, hC]
  have hB : zs (tpR K r) (fun m => pw (tpR K r) (X K r) (sqN (3 * m))) (r + r + 1)
      = zs (tpR K r) (fun d => pw (tpR K r) (pw (tpR K r) (X K r) 3) (3 * sqN d)) (r + r + 1) := by
    unfold zs
    exact sum_ext (toSemi (tpR K r)) _ _ (fun i => by
      show pw (tpR K r) (X K r) (sqN (3 * (Int.ofNat i - Int.ofNat (r + r + 1)))) = pw (tpR K r) (pw (tpR K r) (X K r) 3) (3 * sqN (Int.ofNat i - Int.ofNat (r + r + 1)))
      rw [LibMacMahon.pw_pw, e_sq3, show 3 * (3 * sqN (Int.ofNat i - Int.ofNat (r + r + 1))) = 9 * sqN (Int.ofNat i - Int.ofNat (r + r + 1)) by lib_nat]) _
  rw [hB]
  generalize zs (tpR K r) (fun d => pw (tpR K r) (pw (tpR K r) (X K r) 3) (3 * sqN d)) (r + r + 1) = B
  generalize zs (tpR K r) (fun s => pw (tpR K r) (pw (tpR K r) (X K r) 3) (D0 s)) ((r + r + 1) + (r + r + 1)) = A
  generalize zs (tpR K r) (fun m => pw (tpR K r) (X K r) (sqN (3 * m + 1))) (r + r + 1) = S1
  generalize S18 (tpR K r) (X K r) (r + r + 1) = S
  generalize pw (tpR K r) (X K r) 2 = x2
  lib_ring


#print axioms LibPhi27b.relA
#print axioms LibPhi27b.cubic27

#print axioms LibPhi27b.pw23
#print axioms LibPhi27b.suppS1
