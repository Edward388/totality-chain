/-
  lib/AbelSum.lean — T46 shared library (G1074): summation by parts and Abel's inequality.

  Commutative ring, sequences a b : Nat → R, A k = Σ_{i<k} a_i (LibA0Telescope.ssum):
    abel_id        Σ_{k<N} a_k b_k = A_N b_N + Σ_{k<N} A_{k+1} (b_k − b_{k+1})
  Ordered commutative ring (YMChain.ORing), b nonincreasing on [0, N] with b_N ≥ 0, m ≤ A_k ≤ M for k ≤ N:
    abel_upper     Σ_{k<N} a_k b_k ≤ M b_0
    abel_lower     m b_0 ≤ Σ_{k<N} a_k b_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Telescope
import YMChain
import lib.Semi
import lib.NatLe

namespace LibAbelSum
open DetChain LibRing YMChain LibA0Telescope

variable {R : Type} (K : CRing R) (a b : Nat → R)

def A (k : Nat) : R := ssum K a k

theorem abel_id : ∀ N, ssum K (fun k => K.mul (a k) (b k)) N
    = K.add (K.mul (A K a N) (b N)) (ssum K (fun k => K.mul (A K a (k + 1)) (sub K (b k) (b (k + 1)))) N)
  | 0 => by show K.zero = K.add (K.mul K.zero (b 0)) K.zero; lib_ring
  | N + 1 => by
    show K.add (ssum K (fun k => K.mul (a k) (b k)) N) (K.mul (a N) (b N))
      = K.add (K.mul (K.add (A K a N) (a N)) (b (N + 1)))
          (K.add (ssum K (fun k => K.mul (A K a (k + 1)) (sub K (b k) (b (k + 1)))) N) (K.mul (K.add (A K a N) (a N)) (sub K (b N) (b (N + 1)))))
    rw [abel_id N]; lib_ring

theorem tele_b : ∀ N, ssum K (fun k => sub K (b k) (b (k + 1))) N = sub K (b 0) (b N)
  | 0 => by show K.zero = sub K (b 0) (b 0); lib_ring
  | N + 1 => by
    show K.add (ssum K (fun k => sub K (b k) (b (k + 1))) N) (sub K (b N) (b (N + 1))) = sub K (b 0) (b (N + 1))
    rw [tele_b N]; lib_ring

variable (O : ORing K)

/-- Rewriting both sides of an order relation (local copy of LibPascalLC.congr_le, to keep the import closure small). -/
theorem ab_congr_le {x x' y y' : R} (hx : x = x') (hy : y = y') (h : O.le x y) : O.le x' y' := by
  subst hx; subst hy; exact h

theorem sub_nn {u v : R} (h : O.le v u) : O.le K.zero (sub K u v) :=
  ab_congr_le K O (show K.add v (K.neg v) = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ h (O.le_refl (K.neg v)))

/-- termwise comparison of sums over k < N -/
theorem ssum_le (f g : Nat → R) : ∀ N, (∀ k, k < N → O.le (f k) (g k)) → O.le (ssum K f N) (ssum K g N)
  | 0, _ => O.le_refl _
  | N + 1, h => O.add_le_add _ _ _ _ (ssum_le f g N (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h N (Nat.lt_succ_self N))

theorem ssum_mul_l (c : R) (f : Nat → R) : ∀ N, ssum K (fun k => K.mul c (f k)) N = K.mul c (ssum K f N)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | N + 1 => by show K.add (ssum K (fun k => K.mul c (f k)) N) (K.mul c (f N)) = K.mul c (K.add (ssum K f N) (f N)); rw [ssum_mul_l c f N]; lib_ring

/-- **Abel's inequality (upper)**. -/
theorem abel_upper (M : R) (N : Nat) (hb : ∀ k, k < N → O.le (b (k + 1)) (b k)) (hbN : O.le K.zero (b N))
    (hA : ∀ k, k ≤ N → O.le (A K a k) M) :
    O.le (ssum K (fun k => K.mul (a k) (b k)) N) (K.mul M (b 0)) := by
  rw [abel_id]
  have h1 : O.le (K.mul (A K a N) (b N)) (K.mul M (b N)) := O.mul_le_mul_right _ _ _ (hA N (Nat.le_refl N)) hbN
  have h2 : O.le (ssum K (fun k => K.mul (A K a (k + 1)) (sub K (b k) (b (k + 1)))) N)
      (ssum K (fun k => K.mul M (sub K (b k) (b (k + 1)))) N) :=
    ssum_le K O _ _ N (fun k hk => ab_congr_le K O (by lib_ring) (by lib_ring)
      (O.mul_le_mul_right _ _ _ (hA (k + 1) hk) (sub_nn K O (hb k hk))))
  rw [ssum_mul_l, tele_b] at h2
  exact ab_congr_le K O rfl (by lib_ring) (O.add_le_add _ _ _ _ h1 h2)

/-- **Abel's inequality (lower)**. -/
theorem abel_lower (m : R) (N : Nat) (hb : ∀ k, k < N → O.le (b (k + 1)) (b k)) (hbN : O.le K.zero (b N))
    (hA : ∀ k, k ≤ N → O.le m (A K a k)) :
    O.le (K.mul m (b 0)) (ssum K (fun k => K.mul (a k) (b k)) N) := by
  rw [abel_id]
  have h1 : O.le (K.mul m (b N)) (K.mul (A K a N) (b N)) := O.mul_le_mul_right _ _ _ (hA N (Nat.le_refl N)) hbN
  have h2 : O.le (ssum K (fun k => K.mul m (sub K (b k) (b (k + 1)))) N)
      (ssum K (fun k => K.mul (A K a (k + 1)) (sub K (b k) (b (k + 1)))) N) :=
    ssum_le K O _ _ N (fun k hk => ab_congr_le K O (by lib_ring) (by lib_ring)
      (O.mul_le_mul_right _ _ _ (hA (k + 1) hk) (sub_nn K O (hb k hk))))
  rw [ssum_mul_l, tele_b] at h2
  exact ab_congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 h2)

end LibAbelSum

#print axioms LibAbelSum.abel_id
#print axioms LibAbelSum.abel_upper
#print axioms LibAbelSum.abel_lower

#print axioms LibAbelSum.tele_b
#print axioms LibAbelSum.ab_congr_le
#print axioms LibAbelSum.sub_nn
#print axioms LibAbelSum.ssum_le
#print axioms LibAbelSum.ssum_mul_l
