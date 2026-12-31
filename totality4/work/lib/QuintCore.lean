/-
  lib/QuintCore.lean — T46 shared library (G1087m): the combinatorial core of agent1's 27a-eta.

  Any commutative ring, P^e = 0 for e > r, r < n:
    quint_core   thA n · (Bj n + Bj n) = Z₀(2n) · (W + W),     W = Σ_{|t|≤n+1} (3t+1) P^{t(3t+2)}
  i.e. 2·φ(−P)·Σ_{i≥0}(−1)ⁱ(2i+1)P^{2i(i+1)} = 2·Σ_m(−1)^m P^{2m(3m+1)} · Σ_t (3t+1) P^{t(3t+2)}, truncated
  (with the product forms φ(−P) = (P;P)²/(P²;P²), Jacobi (P⁴;P⁴)³, pentagonal (P⁴;P⁴): φ(−P)(P⁴;P⁴)² = Σ(3t+1)P^{3t²+2t}).
  Chain: QuintW.dbl_eq, QuintSplit.quint_split (ω = castZ), QuintZ, reflection/shift of the s = 1 sum.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintW

namespace LibQuintCore
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQuintRegroup LibQuintSplit LibQuintZ LibQuintW LibQBinom LibCastZ

variable {R : Type} (K : CRing R) (P : R) (r : Nat) (hP : ∀ e, r < e → pw K P e = K.zero)

def Wt (n : Nat) : R := zs K (fun t => K.mul (castZ K (3 * t + 1)) (pw K P (A0 t))) n

theorem A1_negS (t : Int) : A1 (-(t + 1)) = A0 t := by
  apply nat_eq; rw [c_A1, c_A0]; lib_int

theorem negS_eq (n i : Nat) : - Int.ofNat (n + 1 + i) = Int.negSucc (n + i) := by
  rw [show n + 1 + i = (n + i) + 1 by lib_nat]; rfl

include hP in
theorem supp0 (n : Nat) (hn : r < n) : Supp K (fun t => K.mul (castZ K (3 * t + 0)) (pw K P (A0 t))) n := by
  intro i
  have big : r < n + 1 + i := Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i))
  constructor
  · show K.mul _ (pw K P ((n + 1 + i) * (3 * (n + 1 + i) + 2))) = K.zero
    rw [hP _ (Nat.lt_of_lt_of_le big (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))]; lib_ring
  · show K.mul _ (pw K P (A0 (- Int.ofNat (n + 1 + i)))) = K.zero
    rw [negS_eq]
    show K.mul _ (pw K P ((n + i + 1) * (3 * (n + i) + 1))) = K.zero
    rw [hP _ (Nat.lt_of_lt_of_le (by rw [show n + i + 1 = n + 1 + i by lib_nat]; exact big) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))]; lib_ring

include hP in
theorem supp1 (n : Nat) (hn : r < n) : Supp K (fun t => K.mul (castZ K (3 * t + 1)) (pw K P (A1 t))) n := by
  intro i
  have big : r < n + 1 + i := Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i))
  constructor
  · show K.mul _ (pw K P ((3 * (n + 1 + i) + 1) * (n + 1 + i + 1))) = K.zero
    rw [hP _ (Nat.lt_of_lt_of_le (Nat.lt_trans big (Nat.lt_succ_self _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))]; lib_ring
  · show K.mul _ (pw K P (A1 (- Int.ofNat (n + 1 + i)))) = K.zero
    rw [negS_eq]
    show K.mul _ (pw K P ((3 * (n + i) + 2) * (n + i))) = K.zero
    rw [hP _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_add_right n i)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))]; lib_ring

theorem coef_id (t : Int) :
    K.add (castZ K (3 * t + 0)) (K.neg (castZ K (3 * -(t + 1) + 1))) = K.add (castZ K (3 * t + 1)) (castZ K (3 * t + 1)) := by
  rw [← castZ_neg, ← castZ_add, ← castZ_add]
  exact congrArg (castZ K) (by lib_int)

include hP in
theorem T_diff (n : Nat) (hn : r < n) :
    K.add (zs K (fun t => K.mul (castZ K (3 * t + 0)) (pw K P (A0 t))) n) (K.neg (zs K (fun t => K.mul (castZ K (3 * t + 1)) (pw K P (A1 t))) n))
      = K.add (Wt K P (n + 1)) (Wt K P (n + 1)) := by
  let G0 : Int → R := fun t => K.mul (castZ K (3 * t + 0)) (pw K P (A0 t))
  let H1 : Int → R := fun t => K.mul (castZ K (3 * t + 1)) (pw K P (A1 t))
  have h0 : zs K G0 n = zs K G0 (n + 1) := (zs_extend K G0 n 1 (supp0 K P r hP n hn)).symm
  have hS' : Supp K (fun x => H1 (- x)) n := fun i =>
    ⟨(supp1 K P r hP n hn i).2, by
      show H1 (- - Int.ofNat (n + 1 + i)) = K.zero
      rw [show - - Int.ofNat (n + 1 + i) = Int.ofNat (n + 1 + i) by lib_int]
      exact (supp1 K P r hP n hn i).1⟩
  have h1 : zs K H1 n = zs K (fun x => H1 (- (x + 1))) (n + 1) := by
    rw [← zs_neg K H1 n]
    exact (zs_shift_pos K (fun x => H1 (- x)) n 1 0 hS').symm
  show K.add (zs K G0 n) (K.neg (zs K H1 n)) = _
  rw [h0, h1]
  unfold Wt zs
  rw [← sum_neg K]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm (Eq.trans ?_ (sum_add (toSemi K) _ _ _))
  refine sum_ext (toSemi K) _ _ (fun i => ?_) _
  show K.add (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat (n + 1)) + 0)) (pw K P (A0 (Int.ofNat i - Int.ofNat (n + 1)))))
      (K.neg (K.mul (castZ K (3 * -((Int.ofNat i - Int.ofNat (n + 1)) + 1) + 1)) (pw K P (A1 (-((Int.ofNat i - Int.ofNat (n + 1)) + 1))))))
    = K.add (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat (n + 1)) + 1)) (pw K P (A0 (Int.ofNat i - Int.ofNat (n + 1)))))
        (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat (n + 1)) + 1)) (pw K P (A0 (Int.ofNat i - Int.ofNat (n + 1)))))
  rw [A1_negS]
  have hc := coef_id K (Int.ofNat i - Int.ofNat (n + 1))
  lib_lcz K [hc] [pw K P (A0 (Int.ofNat i - Int.ofNat (n + 1)))]

include hP in
/-- **Core identity of 27a-eta (truncated).** -/
theorem quint_core (n : Nat) (hn : r < n) :
    K.mul (thA K P n) (K.add (Bj K P n) (Bj K P n)) = K.mul (Z K P B0 (n + n)) (K.add (Wt K P (n + 1)) (Wt K P (n + 1))) := by
  have hzB : pw K P (2 * prN (Int.ofNat n)) = K.zero :=
    hP _ (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_mul_of_pos_right n (Nat.succ_pos n)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))))
  have hd := dbl_eq K P n
  rw [wA_zero, wB_eq K P n hzB] at hd
  have hs := quint_split K (castZ K) P r hP n hn
  obtain ⟨n0, hn0⟩ : ∃ n0, n = n0 + 1 := match n, hn with | n0 + 1, _ => ⟨n0, rfl⟩
  have hV : n + n = (n0 + n0 + 1) + 1 := by rw [hn0]; lib_nat
  have z2 : zs K (fun m => K.mul (sg K m) (pw K P (B2 m))) (n + n) = K.zero := by
    rw [hV]
    apply z2_zero K P (n0 + n0 + 1)
    apply hP
    show r < 6 * (n0 + n0 + 1 + 2) * (n0 + n0 + 1 + 1)
    have : r < n0 + n0 + 1 + 1 := by
      have h' : n ≤ n0 + n0 + 1 + 1 := by rw [← hV]; exact Nat.le_add_right n n
      exact Nat.lt_of_lt_of_le hn h'
    exact Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
  have z1 : zs K (fun m => K.mul (sg K m) (pw K P (B1 m))) (n + n) = Z K P B0 (n + n) := z1_eq_z0 K P (n + n)
  have z0 : zs K (fun m => K.mul (sg K m) (pw K P (B0 m))) (n + n) = Z K P B0 (n + n) := rfl
  rw [z1, z2, z0] at hs
  have hT := T_diff K P r hP n hn
  have e := hd.symm.trans hs
  have s0 : sg K (0 : Int) = (K.one : R) := rfl
  have s1 : sg K (1 : Int) = K.mul K.one (K.neg (K.one : R)) := rfl
  rw [s0, s1] at e
  generalize thA K P n = A at *
  generalize Bj K P n = B at *
  generalize Z K P B0 (n + n) = Z0 at *
  generalize Wt K P (n + 1) = W at *
  generalize thB K P n = tb at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 0)) (pw K P (A0 t))) n = T0 at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 1)) (pw K P (A1 t))) n = T1 at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 2)) (pw K P (A2 t))) n = T2 at *
  lib_lcz K [e, hT] [K.one, Z0]

end LibQuintCore

#print axioms LibQuintCore.supp0
#print axioms LibQuintCore.supp1
#print axioms LibQuintCore.T_diff
#print axioms LibQuintCore.quint_core

#print axioms LibQuintCore.A1_negS
#print axioms LibQuintCore.negS_eq
#print axioms LibQuintCore.coef_id
