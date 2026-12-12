/-
  ym/R2aBoole — T45, G56e-4b5 [T1] (R2a-3): the Boole remainder of the alternating head.
      dltK_shift   Δ^k(ΔG)_i = Δ^{k+1}G_i
      sgn_bd       −X ≤ x ≤ X  ⇒  −X ≤ (−1)^i·x ≤ X
      alt_abs      −b_i ≤ a_i ≤ b_i (all i)  ⇒  −Σ_{i<n} b_i ≤ Alt_n(a) ≤ Σ_{i<n} b_i
      boole7       2⁷·Alt_m(ΔG) = head(ΔG, m, 7) − Alt_m(Δ⁸G)
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.R2aHelp

namespace R2aBoole

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem dltK_shift (G : Nat → R) : ∀ k i, BooleAlt.dltK K (BooleAlt.dlt K G) k i = BooleAlt.dltK K G (k + 1) i
  | 0, _ => rfl
  | k + 1, i => by
    show K.add (BooleAlt.dltK K (BooleAlt.dlt K G) k (i + 1)) (K.neg (BooleAlt.dltK K (BooleAlt.dlt K G) k i))
      = K.add (BooleAlt.dltK K G (k + 1) (i + 1)) (K.neg (BooleAlt.dltK K G (k + 1) i))
    rw [dltK_shift G k (i + 1), dltK_shift G k i]

theorem sgn_bd : ∀ (i : Nat) (x X : R), O.le (K.neg X) x → O.le x X →
    O.le (K.neg X) (K.mul (AltSplit.sgn K i) x) ∧ O.le (K.mul (AltSplit.sgn K i) x) X
  | 0, x, X, h0, h1 => by
    have e : K.mul (AltSplit.sgn K 0) x = x := by show K.mul K.one x = x; lib_ring
    rw [e]
    exact ⟨h0, h1⟩
  | i + 1, x, X, h0, h1 => by
    have n0 : O.le (K.neg X) (K.neg x) := R2aAbs.negle K O _ _ h1
    have n1 : O.le (K.neg x) X := by
      have t := R2aAbs.negle K O _ _ h0
      exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))
    have ih := sgn_bd i (K.neg x) X n0 n1
    have e : K.mul (AltSplit.sgn K (i + 1)) x = K.mul (AltSplit.sgn K i) (K.neg x) := by
      rw [AltSplit.sgn_succ]
      lib_ring
    rw [e]
    exact ih

theorem alt_abs (a b : Nat → R) (h : ∀ i, O.le (K.neg (b i)) (a i) ∧ O.le (a i) (b i)) : ∀ n,
    O.le (K.neg (sumN K b n)) (BooleAlt.alt K a n) ∧ O.le (BooleAlt.alt K a n) (sumN K b n)
  | 0 => by
    have e : K.neg (sumN K b 0) = K.zero := by show K.neg K.zero = K.zero; lib_ring
    rw [e]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1 => by
    have ih := alt_abs a b h n
    have t := sgn_bd K O n (a n) (b n) (h n).1 (h n).2
    exact R2aHelp.add2 K O _ _ _ _ ih t

theorem boole7 (G : Nat → R) (m : Nat) :
    K.mul (BooleAlt.two K 7) (BooleAlt.alt K (BooleAlt.dlt K G) m)
      = K.add (BooleAlt.head K (BooleAlt.dlt K G) m 7) (K.neg (BooleAlt.alt K (BooleAlt.dltK K G 8) m)) := by
  rw [BooleAlt.boole K (BooleAlt.dlt K G) m 7]
  have e : BooleAlt.alt K (BooleAlt.dltK K (BooleAlt.dlt K G) 7) m = BooleAlt.alt K (BooleAlt.dltK K G 8) m :=
    sumN_ext K _ _ (fun i => by rw [dltK_shift K G 7 i]) m
  rw [e]
  have s : AltSplit.sgn K 7 = K.neg K.one := by
    show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one))
      (K.neg K.one)) (K.neg K.one)) (K.neg K.one) = K.neg K.one
    lib_ring
  rw [s]
  lib_ring

end R2aBoole

#print axioms R2aBoole.dltK_shift
#print axioms R2aBoole.sgn_bd
#print axioms R2aBoole.alt_abs
#print axioms R2aBoole.boole7
