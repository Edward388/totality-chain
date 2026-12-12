/-
  ym/R2aPos — T45, G56e-4b5 [T1] (R2a-5): positivity of the certificate denominator
      dpos   u > 0, x ≥ 0  ⇒  D = 600·x·u + 20000·x² + 9·u⁴ > 0
      fpos   u > 0, x ≥ 0  ⇒  c·u^N·D^k > 0     (c = cN (n+1))
  and the cancellation step  c·u^N·D^k·Φ ≥ 0 ⇒ Φ ≥ 0 (nn_link).
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.IdThmR
import ym.N0Close
import ym.NegBin

namespace R2aPos

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- D = 600·x·u + 20000·x² + 9·u⁴ -/
def D (u x : R) : R :=
  K.add (K.add (K.mul (cN K 600) (K.mul x u)) (K.mul (cN K 20000) (K.mul x x)))
    (K.mul (cN K 9) (K.mul (K.mul u u) (K.mul u u)))

theorem cpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) : YMChain.Pos K O (cN K (n + 1)) :=
  ⟨B2Box.cN_nn K O h1 (n + 1), IdThmR.cN_pos K O h1 h10 n⟩

theorem dpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x : R) (hu : YMChain.Pos K O u)
    (hx : O.le K.zero x) : YMChain.Pos K O (D K u x) := by
  unfold D
  have hc : YMChain.Pos K O (K.mul (cN K 9) (K.mul (K.mul u u) (K.mul u u))) :=
    B2Box.pos_mul K O _ _ (cpos K O h1 h10 8)
      (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hu hu) (B2Box.pos_mul K O _ _ hu hu))
  have hA : O.le K.zero (K.add (K.mul (cN K 600) (K.mul x u)) (K.mul (cN K 20000) (K.mul x x))) := by
    have a1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 600) (O.mul_nonneg _ _ hx hu.1)
    have a2 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 20000) (O.mul_nonneg _ _ hx hx)
    have s := O.add_le_add _ _ _ _ a1 a2
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s
  generalize K.add (K.mul (cN K 600) (K.mul x u)) (K.mul (cN K 20000) (K.mul x x)) = A at hA
  generalize K.mul (cN K 9) (K.mul (K.mul u u) (K.mul u u)) = c at hc
  show YMChain.Pos K O (K.add A c)
  have hD : O.le K.zero (K.add A c) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hA hc.1)
  refine ⟨hD, fun e => hc.2 ?_⟩
  have l : O.le c (K.add A c) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hA (O.le_refl c))
  rw [e] at l
  exact O.le_antisymm _ _ l hc.1

theorem pw_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (ha : YMChain.Pos K O a) :
    ∀ n, YMChain.Pos K O (pwR K a n)
  | 0 => ⟨h1, h10⟩
  | n + 1 => B2Box.pos_mul K O _ _ (pw_pos h1 h10 a ha n) ha

theorem nn_link (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x Φ : R) (hu : YMChain.Pos K O u)
    (hx : O.le K.zero x) (n N k : Nat)
    (h : O.le K.zero (K.mul (K.mul (K.mul (cN K (n + 1)) (pwR K u N)) (pwR K (D K u x) k)) Φ)) :
    O.le K.zero Φ :=
  B2Box.nn_cancel K O _ Φ
    (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (cpos K O h1 h10 n) (pw_pos K O h1 h10 u hu N))
      (pw_pos K O h1 h10 _ (dpos K O h1 h10 u x hu hx) k)) h

end R2aPos

#print axioms R2aPos.cpos
#print axioms R2aPos.dpos
#print axioms R2aPos.pw_pos
#print axioms R2aPos.nn_link
