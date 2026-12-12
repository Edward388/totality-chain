/-
  ym/R2a7Gam — T45, G56e-4b5 [T1] (R2a-7c): generic steps of the Gaussian moment bound Σ_i i^a q^{i²} ≤ L^{a+1}·Γ_a:
      pad       0 ≤ f, n ≤ N  ⇒  Σ_{i<n} f ≤ Σ_{i<N} f
      cN_blk    L·j + L = L·(j + 1)  (as cN)
      blk_pow   (L(j+1))^a = L^a·(j+1)^a
      split     Σ_{j<J+n} F = Σ_{j<J} F + Σ_{k<n} F(J + k)
      tail_pw   0 ≤ h ≤ 1  ⇒  h^{(J+k)²} ≤ h^{J·J}·(h^J)^k
      h_le      (1 + N·x)·q^N ≤ 1, c ≤ N·x (c, N as cN)  ⇒  (1 + c)·q^N ≤ 1
  Lean 4 core only, no axioms.
-/
import ym.GaussMom

namespace R2a7Gam

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pad (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) (n : Nat) : ∀ d, O.le (sumN K f n) (sumN K f (n + d))
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := pad f hf n d
    have t := O.add_le_add _ _ _ _ ih (hf (n + d))
    show O.le (sumN K f n) (K.add (sumN K f (n + d)) (f (n + d)))
    exact O.le_trans _ _ _ (GaussMom.le_eq K O _ _ (by lib_ring)) t

theorem pad_le (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) (n N : Nat) (h : n ≤ N) :
    O.le (sumN K f n) (sumN K f N) := by
  obtain ⟨d, e⟩ := Nat.le.dest h
  rw [← e]
  exact pad K O f hf n d

theorem cN_blk (L j : Nat) : cN K (L * j + L) = K.mul (cN K L) (cN K (j + 1)) := by
  have e : L * (j + 1) = L * j + L := rfl
  rw [← SU2CharExp.cN_mul K L (j + 1), e]

theorem pw_mul' (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pw_mul' a b n]
    generalize pwR K a n = p
    generalize pwR K b n = r
    lib_ring

theorem blk_pow (L j a : Nat) : pwR K (cN K (L * j + L)) a = K.mul (pwR K (cN K L) a) (pwR K (cN K (j + 1)) a) := by
  rw [cN_blk K L j, pw_mul' K]

theorem split (F : Nat → R) (J n : Nat) :
    sumN K F (J + n) = K.add (sumN K F J) (sumN K (fun k => F (J + k)) n) :=
  GaussMom.sum_shift K F J n

theorem sq_tail (J k : Nat) : J * J + J * k ≤ (J + k) * (J + k) :=
  Nat.le.intro (k := J * k + k * k) (by lib_nat)

theorem tail_pw (h1 : O.le K.zero K.one) (h : R) (h0 : O.le K.zero h) (hh : O.le h K.one) (J k : Nat) :
    O.le (pwR K h ((J + k) * (J + k))) (K.mul (pwR K h (J * J)) (pwR K (pwR K h J) k)) := by
  rw [← GaussMom.pw_pow K h J k, ← GKS.pwR_add]
  exact ConeBound.pw_anti K O h1 h h0 hh _ _ (sq_tail J k)

theorem h_le (h1 : O.le K.zero K.one) (q x c t : R) (hq : O.le K.zero q) (hct : O.le c t)
    (hb : O.le (K.mul (K.add K.one t) q) K.one) : O.le (K.mul (K.add K.one c) q) K.one := by
  have s := O.mul_le_mul_right _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) hct) hq
  exact O.le_trans _ _ _ s hb

end R2a7Gam

#print axioms R2a7Gam.pad
#print axioms R2a7Gam.pad_le
#print axioms R2a7Gam.cN_blk
#print axioms R2a7Gam.pw_mul'
#print axioms R2a7Gam.blk_pow
#print axioms R2a7Gam.split
#print axioms R2a7Gam.sq_tail
#print axioms R2a7Gam.tail_pw
#print axioms R2a7Gam.h_le
