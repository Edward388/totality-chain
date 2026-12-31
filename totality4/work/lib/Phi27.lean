/-
  lib/Phi27.lean — T46 shared library (G1100b): exponent identities for (x³;x³)² = φ(x⁹)ψ(x²) − x²φ(x)ψ(x¹⁸).

    e_D0      3·D0 σ = 6·p(σ)                   (x^{3σ(3σ+1)} = (x²)^{3p(σ)})
    e_E1p     3·E1p σ = sqN(3σ+2) + 2           (x^{9σ²+12σ+6} = x²·x^{(3σ+2)²})
    e_prN     9·prN(i) = 18·tri(i+1)            (i ≥ 0)
    e_sq3     sqN(3m) = 9·sqN m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentSq

namespace LibPhi27
open DetChain LibRing LibSum LibSemi LibInt LibQuintTerm LibCl6Term LibPent2Term LibQBinom LibQuintProd LibPsi3

theorem e_D0 (s : Int) : 3 * D0 s = 3 * (2 * C1 s) := by
  apply nat_eq
  show 3 * Int.ofNat (D0 s) = 3 * (2 * Int.ofNat (C1 s))
  rw [c_D0, c2_C1]

theorem e_E1p (s : Int) : 3 * E1p s = sqN (3 * s + 2) + 2 := by
  apply nat_eq
  show 3 * Int.ofNat (E1p s) = Int.ofNat (sqN (3 * s + 2)) + 2
  rw [c_E1p, c_sqN]; lib_int

theorem e_prN (i : Nat) : 9 * prN (Int.ofNat i) = 18 * tri (i + 1) := by
  show 9 * (i * (i + 1)) = 18 * tri (i + 1)
  rw [← tri_dbl i]; lib_nat

theorem e_sq3 (m : Int) : sqN (3 * m) = 9 * sqN m := by
  apply nat_eq
  show Int.ofNat (sqN (3 * m)) = 9 * Int.ofNat (sqN m)
  rw [c_sqN, c_sqN]; lib_int

theorem sqN_32_neg (m : Int) : sqN (3 * (-m - 1) + 2) = sqN (3 * m + 1) := by
  apply nat_eq; rw [c_sqN, c_sqN]; lib_int

section Rel
variable {R : Type} (K : CRing R) (x : R)
open LibZSum LibZSplit LibZPow

def S18 (W : Nat) : R := sum (toSemi K) (fun c => pw K x (18 * tri (c + 1))) (rng W)

theorem relD (N : Nat) (hz : pw K x (18 * tri (N + 1)) = K.zero) :
    zs K (fun d => pw K (pw K x 3) (3 * prN d)) N = K.add (S18 K x N) (S18 K x N) := by
  unfold S18
  rw [zs_halves, sum_rng_succ (toSemi K) _ N]
  have hpos : ∀ i : Nat, pw K (pw K x 3) (3 * prN (Int.ofNat i)) = pw K x (18 * tri (i + 1)) := fun i => by
    rw [LibMacMahon.pw_pw, show 3 * (3 * prN (Int.ofNat i)) = 9 * prN (Int.ofNat i) by lib_nat, e_prN]
  have hneg : ∀ i : Nat, pw K (pw K x 3) (3 * prN (- Int.ofNat (i + 1))) = pw K x (18 * tri (i + 1)) := fun i => by
    rw [LibQuintW.prN_negS, hpos]
  rw [hpos N, hz, sum_ext (toSemi K) _ _ (fun i => hpos i) _, sum_ext (toSemi K) _ _ (fun i => hneg i) _]
  show K.add (K.add _ K.zero) _ = _
  lib_ring

variable (r : Nat) (hP : ∀ e, r < e → pw K x e = K.zero)

include hP in
theorem relC (V : Nat) (hV : r < V) :
    zs K (fun s => pw K (pw K x 3) (E1p s)) (V + 1) = K.mul (pw K x 2) (zs K (fun m => pw K x (sqN (3 * m + 1))) (V + 1)) := by
  let g : Int → R := fun m => pw K x (sqN (3 * m + 1))
  have hg : Supp K g V := fun i => ⟨by
      show pw K x (sqN (3 * Int.ofNat (V + 1 + i) + 1)) = K.zero
      apply hP
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hV (by
        show V ≤ (3 * (V + 1 + i) + 1) * (3 * (V + 1 + i) + 1)
        exact Nat.le_trans (by rw [show 3 * (V + 1 + i) + 1 = V + (2 * V + 3 * i + 4) by lib_nat]; exact Nat.le_add_right _ _) (LibQuintRegroup.le_sq' _))) (Nat.le_refl _),
    by
      show pw K x (sqN (3 * - Int.ofNat (V + 1 + i) + 1)) = K.zero
      apply hP
      rw [show 3 * - Int.ofNat (V + 1 + i) + 1 = - Int.ofNat (3 * (V + i) + 2) by
        show 3 * -(Int.ofNat V + 1 + Int.ofNat i) + 1 = -(3 * (Int.ofNat V + Int.ofNat i) + 2); lib_int, LibQuintSplit.sqN_negOfNat]
      exact Nat.lt_of_lt_of_le hV (Nat.le_trans (by rw [show 3 * (V + i) + 2 = V + (2 * V + 3 * i + 2) by lib_nat]; exact Nat.le_add_right _ _) (LibQuintRegroup.le_sq' _))⟩
  have h1 : zs K (fun s => pw K (pw K x 3) (E1p s)) (V + 1) = K.mul (pw K x 2) (zs K (fun s => pw K x (sqN (3 * s + 2))) (V + 1)) := by
    unfold zs
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun i => ?_) _) (mul_sum (toSemi K) _ _ _).symm
    show pw K (pw K x 3) (E1p _) = K.mul (pw K x 2) (pw K x (sqN (3 * _ + 2)))
    rw [LibMacMahon.pw_pw, e_E1p, LibLucasDbl.pw_add' K x _ 2, K.mul_comm]
  rw [h1]
  refine congrArg (K.mul (pw K x 2)) ?_
  calc zs K (fun s => pw K x (sqN (3 * s + 2))) (V + 1)
      = zs K (fun s => pw K x (sqN (3 * -s + 2))) (V + 1) := (zs_neg K (fun s => pw K x (sqN (3 * s + 2))) (V + 1)).symm
    _ = zs K (fun s => g (s - Int.ofNat 1)) (V + (1 + 0)) := by
        unfold zs
        exact sum_ext (toSemi K) _ _ (fun i => by
          show pw K x (sqN (3 * -(Int.ofNat i - Int.ofNat (V + 1)) + 2)) = pw K x (sqN (3 * (Int.ofNat i - Int.ofNat (V + (1 + 0)) - Int.ofNat 1) + 1))
          rw [← LibDissect3.sqN_neg (3 * -(Int.ofNat i - Int.ofNat (V + 1)) + 2)]
          exact congrArg (fun z => pw K x (sqN z)) (by show _ = 3 * (Int.ofNat i - (Int.ofNat V + (1 + 0)) - 1) + 1; show -(3 * -(Int.ofNat i - (Int.ofNat V + 1)) + 2) = _; lib_int)) _
    _ = zs K g V := zs_shift_neg K g V 1 0 hg
    _ = zs K g (V + 1) := (zs_extend K g V 1 hg).symm

end Rel

end LibPhi27

#print axioms LibPhi27.e_D0
#print axioms LibPhi27.e_E1p
#print axioms LibPhi27.e_prN
#print axioms LibPhi27.sqN_32_neg
#print axioms LibPhi27.relD
#print axioms LibPhi27.relC

#print axioms LibPhi27.e_sq3
