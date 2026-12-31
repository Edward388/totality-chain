/-
  lib/VietaFull.lean — T46 shared library, cycle 429 (G95): full Vieta — coefficients = coefficients of Π(x − r_i).

  Any commutative ring (first part) / field (end):
    mulLin r f        coefficients of (x − r)·f:  0 ↦ −r f_0,  j+1 ↦ f_j − r f_{j+1}
    pl r m            coefficients of Π_{i<m} (x − r_i) (pl 0 = 1)
    ev f D x          Σ_{j<D} f_j x^j
    ev_mulLin         ev (mulLin r f) (D+1) x = x ev f D x − r ev f (D+1) x
    pl_big / pl_top   j > m ⇒ pl_j = 0,  pl_m = 1
    ev_pl             ev (pl r (m+1)) (m+2) x = (x − r_m) ev (pl r m) (m+1) x
    pl_root           i < m ⇒ ev (pl r m) (m+1) r_i = 0
    vieta_full        field, p(x) = x^{n+1} + Σ c_j x^j with distinct roots r_0…r_n:  c_j = pl r (n+1) j  (j ≤ n)
  (The difference Σ_{j≤n}(c_j − pl_j) x^j vanishes at n+1 points → uniqueness of solutions of the Vandermonde system (LinSolve.solve_unique).)
  Lean 4 core only, no axioms.
-/
import lib.CircParseval
import lib.LinSolve

namespace LibVietaFull
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def mulLin (r : R) (f : Nat → R) : Nat → R
  | 0 => K.neg (K.mul r (f 0))
  | j + 1 => K.add (f j) (K.neg (K.mul r (f (j + 1))))

def pl (r : Nat → R) : Nat → Nat → R
  | 0 => fun j => indK (toSemi K) (decide (j = 0))
  | m + 1 => mulLin K (r m) (pl r m)

def ev (f : Nat → R) (D : Nat) (x : R) : R := sum (toSemi K) (fun j => K.mul (f j) (pw K x j)) (rng D)

theorem ev_succ (f : Nat → R) (D : Nat) (x : R) : ev K f (D + 1) x = K.add (ev K f D x) (K.mul (f D) (pw K x D)) :=
  LibDetRankOne.sum_snoc K _ D

theorem ev_mulLin (r : R) (f : Nat → R) (x : R) : ∀ D,
    ev K (mulLin K r f) (D + 1) x = K.add (K.mul x (ev K f D x)) (K.neg (K.mul r (ev K f (D + 1) x)))
  | 0 => by
    rw [ev_succ K (mulLin K r f) 0, ev_succ K f 0]
    show K.add K.zero (K.mul (K.neg (K.mul r (f 0))) K.one) = K.add (K.mul x K.zero) (K.neg (K.mul r (K.add K.zero (K.mul (f 0) K.one))))
    lib_ring
  | D + 1 => by
    rw [ev_succ K (mulLin K r f) (D + 1), ev_mulLin r f x D, ev_succ K f (D + 1), ev_succ K f D]
    show K.add (K.add (K.mul x (ev K f D x)) (K.neg (K.mul r (K.add (ev K f D x) (K.mul (f D) (pw K x D))))))
        (K.mul (K.add (f D) (K.neg (K.mul r (f (D + 1))))) (K.mul (pw K x D) x))
      = K.add (K.mul x (K.add (ev K f D x) (K.mul (f D) (pw K x D))))
        (K.neg (K.mul r (K.add (K.add (ev K f D x) (K.mul (f D) (pw K x D))) (K.mul (f (D + 1)) (K.mul (pw K x D) x)))))
    lib_ring

theorem pl_big (r : Nat → R) : ∀ m j, m < j → pl K r m j = K.zero
  | 0, j, h => by
    show indK (toSemi K) (decide (j = 0)) = K.zero
    rw [decide_eq_false (Nat.ne_of_gt h)]; rfl
  | m + 1, j, h => by
    cases j with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ j' =>
      show K.add (pl K r m j') (K.neg (K.mul (r m) (pl K r m (j' + 1)))) = K.zero
      rw [pl_big r m j' (Nat.lt_of_succ_lt_succ h), pl_big r m (j' + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self _))]
      lib_ring

theorem pl_top (r : Nat → R) : ∀ m, pl K r m m = K.one
  | 0 => by show indK (toSemi K) (decide ((0 : Nat) = 0)) = K.one; rw [decide_eq_true rfl]; rfl
  | m + 1 => by
    show K.add (pl K r m m) (K.neg (K.mul (r m) (pl K r m (m + 1)))) = K.one
    rw [pl_top r m, pl_big K r m (m + 1) (Nat.lt_succ_self m)]; lib_ring

theorem ev_pl (r : Nat → R) (m : Nat) (x : R) :
    ev K (pl K r (m + 1)) (m + 2) x = K.mul (K.add x (K.neg (r m))) (ev K (pl K r m) (m + 1) x) := by
  show ev K (mulLin K (r m) (pl K r m)) (m + 1 + 1) x = _
  rw [ev_mulLin, ev_succ K (pl K r m) (m + 1), pl_big K r m (m + 1) (Nat.lt_succ_self m)]
  show K.add (K.mul x (ev K (pl K r m) (m + 1) x)) (K.neg (K.mul (r m) (K.add (ev K (pl K r m) (m + 1) x) (K.mul K.zero _)))) = _
  lib_ring

theorem pl_root (r : Nat → R) : ∀ m i, i < m → ev K (pl K r m) (m + 1) (r i) = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    rw [ev_pl]
    cases Nat.decEq i m with
    | isTrue e => rw [e]; lib_ring
    | isFalse e => rw [pl_root r m i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)]; lib_ring

/-- **Vieta: c_j = (x^j coefficient of Π_{i≤n}(x − r_i))** (field, distinct roots). -/
theorem vieta_full (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (c : Nat → R) (n : Nat) (r : Nat → R)
    (hroot : ∀ i, i < n + 1 → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)
    (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) (j : Nat) (hj : j < n + 1) :
    c j = pl K r (n + 1) j := by
  have ⟨d', hd'⟩ := hinv _ (LibVandDet.vand_ne K hK h10 (n + 1) r hdist)
  let a : Nat → R := fun l => K.add (c l) (K.neg (pl K r (n + 1) l))
  have hW : ∀ i, i < n + 1 → mvec (toSemi K) (n + 1) (LibVandDet.vand K r) a i
      = mvec (toSemi K) (n + 1) (LibVandDet.vand K r) (fun _ => K.zero) i := by
    intro i hi
    have hq := pl_root K r (n + 1) i hi
    rw [ev_succ, pl_top] at hq
    have hp := hroot i hi
    show sum (toSemi K) (fun l => K.mul (pw K (r i) l) (K.add (c l) (K.neg (pl K r (n + 1) l)))) (rng (n + 1))
      = sum (toSemi K) (fun l => K.mul (pw K (r i) l) K.zero) (rng (n + 1))
    rw [show sum (toSemi K) (fun l => K.mul (pw K (r i) l) K.zero) (rng (n + 1)) = K.zero from
      (sum_ext (toSemi K) _ (fun _ => K.zero) (fun l => by lib_ring) _).trans (sum_zero (toSemi K) _)]
    have hs : sum (toSemi K) (fun l => K.mul (pw K (r i) l) (K.add (c l) (K.neg (pl K r (n + 1) l)))) (rng (n + 1))
        = K.add (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1)))
            (K.neg (ev K (pl K r (n + 1)) (n + 1) (r i))) := by
      rw [show ev K (pl K r (n + 1)) (n + 1) (r i)
          = sum (toSemi K) (fun l => K.mul (pl K r (n + 1) l) (pw K (r i) l)) (rng (n + 1)) from rfl, ← LibSum.sum_neg]
      refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
      exact sum_ext (toSemi K) _ _ (fun l => by show _ = K.add (K.mul (c l) _) (K.neg (K.mul (pl K r (n + 1) l) _)); lib_ring) _
    rw [hs]
    generalize sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1)) = S at hp ⊢
    generalize ev K (pl K r (n + 1)) (n + 1) (r i) = E at hq ⊢
    rw [show K.add S (K.neg E) = K.add (K.add (pw K (r i) (n + 1)) S) (K.neg (K.add E (K.mul K.one (pw K (r i) (n + 1))))) by lib_ring,
      hp, hq]; lib_ring
  have := LibLinSolve.solve_unique K (n + 1) (LibVandDet.vand K r) d' hd' a (fun _ => K.zero) hW j hj
  have e : K.add (c j) (K.neg (pl K r (n + 1) j)) = K.zero := this
  rw [show c j = K.add (K.add (c j) (K.neg (pl K r (n + 1) j))) (pl K r (n + 1) j) by lib_ring, e]; lib_ring

end LibVietaFull

#print axioms LibVietaFull.ev_mulLin
#print axioms LibVietaFull.pl_root
#print axioms LibVietaFull.vieta_full

#print axioms LibVietaFull.ev_succ
#print axioms LibVietaFull.pl_big
#print axioms LibVietaFull.pl_top
#print axioms LibVietaFull.ev_pl
