/-
  lib/LiggettConv.lean — T46 shared library (G1350, step 3): the Liggett link at every index.

  Any commutative ring. y_j = C(n,j) β_j, z = (s + t x) · y, i.e. z_k = s y_k + t y_(k−1) (y_(−1) = 0):
    link_all      (n+1) z_k = C(n+1,k) · G_k   for every k, G = LibLiggettFin.gg n s t β
  With LibLiggettIter this says: multiplying C(n,·)β (β finitely supported log-concave) by s + t x gives
  C(n+1,·)·G/(n+1) with G finitely supported log-concave — Liggett's theorem for a linear factor, all indices.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiggettIter
import lib.LiggettLink

namespace LibLiggettConv
open DetChain LibRing LibNewton LibBinom LibLiggettFin LibMacMahon

variable {R : Type} (K : CRing R)

def yy (n : Nat) (β : Nat → R) (j : Nat) : R := K.mul (castN K (C n j)) (β j)

def zz (n : Nat) (s t : R) (β : Nat → R) (k : Nat) : R := K.add (K.mul s (yy K n β k)) (K.mul t (sh K (yy K n β) k))

/-- **Link at every index**: (n+1) z_k = C(n+1,k) G_k. -/
theorem link_all (n : Nat) (s t : R) (β : Nat → R) (k : Nat) :
    K.mul (castN K (n + 1)) (zz K n s t β k) = K.mul (castN K (C (n + 1) k)) (gg K n s t β k) := by
  cases k with
  | zero =>
    show K.mul (castN K (n + 1)) (K.add (K.mul s (K.mul (castN K (C n 0)) (β 0))) (K.mul t K.zero))
      = K.mul (castN K (C (n + 1) 0)) (K.add (K.mul (K.mul (castN K (n + 1 - 0)) s) (β 0)) (K.mul (K.mul (castN K 0) t) K.zero))
    rw [C_zero_right, C_zero_right, show n + 1 - 0 = n + 1 from rfl]
    show _ = K.mul (K.add K.one K.zero) _
    show K.mul (castN K (n + 1)) (K.add (K.mul s (K.mul (K.add K.one K.zero) (β 0))) (K.mul t K.zero)) = _
    lib_ring
  | succ m =>
    show K.mul (castN K (n + 1)) (K.add (K.mul s (K.mul (castN K (C n (m + 1))) (β (m + 1)))) (K.mul t (K.mul (castN K (C n m)) (β m))))
      = K.mul (castN K (C (n + 1) (m + 1))) (K.add (K.mul (K.mul (castN K (n + 1 - (m + 1))) s) (β (m + 1))) (K.mul (K.mul (castN K (m + 1)) t) (β m)))
    cases Nat.lt_or_ge m n with
    | inl h =>
      obtain ⟨q, hq⟩ := exists_add (show m + 1 ≤ n from h)
      subst hq
      have l := LibLiggettLink.link K β s t m q
      have e : m + 1 + q + 1 - (m + 1) = q + 1 := by
        rw [show m + 1 + q + 1 = (m + 1) + (q + 1) by lib_nat]; exact sub_left' (m + 1) (q + 1)
      rw [e]
      rw [show K.add (K.mul s (K.mul (castN K (C (m + 1 + q) (m + 1))) (β (m + 1)))) (K.mul t (K.mul (castN K (C (m + 1 + q) m)) (β m)))
        = K.add (K.mul (K.mul s (castN K (C (m + 1 + q) (m + 1)))) (β (m + 1))) (K.mul (K.mul t (castN K (C (m + 1 + q) m))) (β m)) by lib_ring]
      exact l
    | inr h =>
      obtain ⟨d, hd⟩ := exists_add h
      subst hd
      have c1 : C n (n + d + 1) = 0 := by
        rw [show n + d + 1 = n + 1 + d by lib_nat]; exact C_gt n d
      rw [c1]
      cases d with
      | zero =>
        rw [show n + 0 = n from rfl, LibFermat.C_self, LibFermat.C_self,
          show n + 1 - (n + 1) = 0 from sub_left' (n + 1) 0]
        show K.mul (castN K (n + 1)) (K.add (K.mul s (K.mul K.zero (β (n + 1)))) (K.mul t (K.mul (K.add K.one K.zero) (β n))))
          = K.mul (K.add K.one K.zero) (K.add (K.mul (K.mul K.zero s) (β (n + 1))) (K.mul (K.mul (castN K (n + 1)) t) (β n)))
        lib_ring
      | succ e =>
        have c2 : C n (n + (e + 1)) = 0 := by
          rw [show n + (e + 1) = n + 1 + e by lib_nat]; exact C_gt n e
        have c3 : C (n + 1) (n + (e + 1) + 1) = 0 := by
          rw [show n + (e + 1) + 1 = n + 1 + 1 + e by lib_nat]; exact C_gt (n + 1) e
        rw [c2, c3]
        show K.mul (castN K (n + 1)) (K.add (K.mul s (K.mul K.zero _)) (K.mul t (K.mul K.zero _))) = K.mul K.zero _
        lib_ring

end LibLiggettConv

#print axioms LibLiggettConv.link_all
