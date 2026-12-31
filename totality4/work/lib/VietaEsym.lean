/-
  lib/VietaEsym.lean — T46 shared library, cycle 435 (G97): coefficients of Π(x − r_i) = signed elementary symmetric polynomials.

  Any commutative ring:
    Lr r m          [r_{m−1}, …, r_0]   (Lr (m+1) = r_m :: Lr m)
    len_Lr          length m
    pl_esym         j + k = m ⇒ pl r m j = (−1)^k e_k(r_0, …, r_{m−1})     (VietaGen.esym, VietaFull.pl)
    vieta_esym      field, distinct roots: c_j = (−1)^k e_k(r)  (j + k = n + 1)  — Vieta's original form
  Lean 4 core only, no axioms.
-/
import lib.Circ2
import lib.VietaGen

namespace LibVietaEsym
open DetChain LibRing LibSum LibSemi LibLegSum LibDet LibVietaGen LibVietaFull

variable {R : Type} (K : CRing R)

def Lr (r : Nat → R) : Nat → List R
  | 0 => []
  | m + 1 => r m :: Lr r m

theorem len_Lr (r : Nat → R) : ∀ m, (Lr r m).length = m
  | 0 => rfl
  | m + 1 => by show (Lr r m).length + 1 = m + 1; rw [len_Lr r m]

theorem pl_esym (r : Nat → R) : ∀ m j k, j + k = m → pl K r m j = K.mul (sg K k) (esym K (Lr r m) k)
  | 0, j, k, h => by
    have hj : j = 0 := Nat.le_antisymm (h ▸ Nat.le_add_right j k) (Nat.zero_le _)
    have hk : k = 0 := Nat.le_antisymm (h ▸ Nat.le_add_left k j) (Nat.zero_le _)
    subst hj; subst hk
    show indK (toSemi K) (decide ((0 : Nat) = 0)) = K.mul K.one K.one
    rw [decide_eq_true rfl]; show K.one = _; lib_ring
  | m + 1, 0, k, h => by
    have hk : k = m + 1 := by rw [← h]; lib_nat
    subst hk
    show K.neg (K.mul (r m) (pl K r m 0)) = K.mul (K.mul (sg K m) (K.neg K.one))
      (K.add (esym K (Lr r m) (m + 1)) (K.mul (r m) (esym K (Lr r m) m)))
    rw [pl_esym r m 0 m (by lib_nat), esym_big K (Lr r m) (m + 1) (by rw [len_Lr]; exact Nat.lt_succ_self m)]
    lib_ring
  | m + 1, j' + 1, k, h => by
    have h' : j' + k = m := Nat.succ.inj (show (j' + k) + 1 = m + 1 by rw [← h]; lib_nat)
    show K.add (pl K r m j') (K.neg (K.mul (r m) (pl K r m (j' + 1)))) = _
    rw [pl_esym r m j' k h']
    cases k with
    | zero =>
      have hj : j' = m := h'
      subst hj
      rw [pl_big K r j' (j' + 1) (Nat.lt_succ_self j')]
      show K.add (K.mul K.one (esym K (Lr r j') 0)) _ = K.mul K.one (esym K (r j' :: Lr r j') 0)
      rw [esym_zero, esym_zero]; lib_ring
    | succ k' =>
      rw [pl_esym r m (j' + 1) k' (by rw [← h']; lib_nat)]
      show _ = K.mul (K.mul (sg K k') (K.neg K.one)) (K.add (esym K (Lr r m) (k' + 1)) (K.mul (r m) (esym K (Lr r m) k')))
      show K.add (K.mul (K.mul (sg K k') (K.neg K.one)) (esym K (Lr r m) (k' + 1))) _ = _
      lib_ring

/-- **Vieta (original form): c_j = (−1)^k e_k(r_0, …, r_n), j + k = n + 1.** -/
theorem vieta_esym (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (c : Nat → R) (n : Nat) (r : Nat → R)
    (hroot : ∀ i, i < n + 1 → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)
    (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) (j k : Nat) (hjk : j + k = n + 1) (hj : j < n + 1) :
    c j = K.mul (sg K k) (esym K (Lr r (n + 1)) k) := by
  rw [vieta_full K hK h10 hinv c n r hroot hdist j hj]
  exact pl_esym K r (n + 1) j k hjk

end LibVietaEsym

#print axioms LibVietaEsym.pl_esym
#print axioms LibVietaEsym.vieta_esym

#print axioms LibVietaEsym.len_Lr
