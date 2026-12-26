/-
  lang/ZetaQuartic — LGL Shimura step, piece E9 (rationality of the genus one zeta function as a recurrence).
  The Lefschetz counts N_n = 1 + q^n − s_n (s_n = s_n(a, q) of lang/FrobTrace2) satisfy the linear recurrence whose
  characteristic polynomial is the denominator times the numerator of Z(T), reversed:
      (X − 1)(X − q)(X^2 − aX + q) = X^4 − e1 X^3 + e2 X^2 − e3 X + e4,
      e1 = 1 + q + a,  e2 = q + a(1 + q) + q,  e3 = aq + q(1 + q),  e4 = q^2                       (quartic)
  so N_(n+4) = e1 N_(n+3) − e2 N_(n+2) + e3 N_(n+1) − e4 N_n for every n (count_rec): Z(T) is rational and the counts
  over all F_(q^n) follow from a and q. The three pieces: constants (one_rec), q^n (qpow_rec), s_n (s_rec).
    R4, quartic, one_rec, qpow_rec, s_rec, R4_add, R4_neg, count_rec
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace ZetaQuartic

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- x_(n+4) − e1 x_(n+3) + e2 x_(n+2) − e3 x_(n+1) + e4 x_n. -/
def R4 (a q : R) (x : Nat → R) (n : Nat) : R :=
  K.add (K.add (K.add (K.add (x (n + 4)) (K.neg (K.mul (K.add (K.add K.one q) a) (x (n + 3)))))
    (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (x (n + 2))))
    (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (x (n + 1)))))
    (K.mul (K.mul q q) (x n))

/-- **the quartic is (X − 1)(X − q)(X^2 − aX + q).** -/
theorem quartic (a q X : R) :
    K.add (K.add (K.add (K.add (K.mul (K.mul X X) (K.mul X X)) (K.neg (K.mul (K.add (K.add K.one q) a) (K.mul X (K.mul X X)))))
      (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (K.mul X X)))
      (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) X)))
      (K.mul (K.mul q q) K.one)
    = K.mul (K.mul (K.add X (K.neg K.one)) (K.add X (K.neg q))) (K.add (K.add (K.mul X X) (K.neg (K.mul a X))) q) := by
  lib_ring

theorem one_rec (a q : R) (n : Nat) : R4 K a q (fun _ => K.one) n = K.zero := by
  show K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.add K.one q) a) K.one)))
    (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) K.one))
    (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) K.one)))
    (K.mul (K.mul q q) K.one) = K.zero
  lib_ring

theorem qpow_rec (a q : R) (n : Nat) : R4 K a q (powR K q) n = K.zero := by
  show K.add (K.add (K.add (K.add (K.mul q (K.mul q (K.mul q (K.mul q (powR K q n)))))
    (K.neg (K.mul (K.add (K.add K.one q) a) (K.mul q (K.mul q (K.mul q (powR K q n)))))))
    (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (K.mul q (K.mul q (powR K q n)))))
    (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (K.mul q (powR K q n)))))
    (K.mul (K.mul q q) (powR K q n)) = K.zero
  lib_ring

theorem s_rec (a q : R) (n : Nat) : R4 K a q (sN K a q) n = K.zero := by
  have h2 : sN K a q (n + 2) = K.add (K.mul a (sN K a q (n + 1))) (K.neg (K.mul q (sN K a q n))) := rfl
  have h3 : sN K a q (n + 3) = K.add (K.mul a (sN K a q (n + 2))) (K.neg (K.mul q (sN K a q (n + 1)))) := rfl
  have h4 : sN K a q (n + 4) = K.add (K.mul a (sN K a q (n + 3))) (K.neg (K.mul q (sN K a q (n + 2)))) := rfl
  show K.add (K.add (K.add (K.add (sN K a q (n + 4)) (K.neg (K.mul (K.add (K.add K.one q) a) (sN K a q (n + 3)))))
    (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (sN K a q (n + 2))))
    (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (sN K a q (n + 1)))))
    (K.mul (K.mul q q) (sN K a q n)) = K.zero
  rw [h4, h3, h2]
  lib_ring

theorem R4_add (a q : R) (x y : Nat → R) (n : Nat) :
    R4 K a q (fun m => K.add (x m) (y m)) n = K.add (R4 K a q x n) (R4 K a q y n) := by
  show K.add (K.add (K.add (K.add (K.add (x (n + 4)) (y (n + 4)))
      (K.neg (K.mul (K.add (K.add K.one q) a) (K.add (x (n + 3)) (y (n + 3))))))
      (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (K.add (x (n + 2)) (y (n + 2)))))
      (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (K.add (x (n + 1)) (y (n + 1))))))
      (K.mul (K.mul q q) (K.add (x n) (y n)))
    = K.add (R4 K a q x n) (R4 K a q y n)
  unfold R4
  lib_ring

theorem R4_neg (a q : R) (x : Nat → R) (n : Nat) :
    R4 K a q (fun m => K.neg (x m)) n = K.neg (R4 K a q x n) := by
  show K.add (K.add (K.add (K.add (K.neg (x (n + 4)))
      (K.neg (K.mul (K.add (K.add K.one q) a) (K.neg (x (n + 3))))))
      (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (K.neg (x (n + 2)))))
      (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (K.neg (x (n + 1))))))
      (K.mul (K.mul q q) (K.neg (x n)))
    = K.neg (R4 K a q x n)
  unfold R4
  lib_ring

/-- **N_n = 1 + q^n − s_n satisfies the quartic recurrence: the zeta function is rational.** -/
theorem count_rec (a q : R) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (sN K a q n))) (n : Nat) :
    K.add (K.add (K.add (K.add (N (n + 4)) (K.neg (K.mul (K.add (K.add K.one q) a) (N (n + 3)))))
      (K.mul (K.add (K.add q (K.mul a (K.add K.one q))) q) (N (n + 2))))
      (K.neg (K.mul (K.add (K.mul a q) (K.mul q (K.add K.one q))) (N (n + 1)))))
      (K.mul (K.mul q q) (N n)) = K.zero := by
  show R4 K a q N n = K.zero
  have e : R4 K a q N n
      = R4 K a q (fun m => K.add (K.add K.one (powR K q m)) (K.neg (sN K a q m))) n := by
    unfold R4
    rw [hN (n + 4), hN (n + 3), hN (n + 2), hN (n + 1), hN n]
  refine e.trans ((R4_add K a q (fun m => K.add K.one (powR K q m)) (fun m => K.neg (sN K a q m)) n).trans ?_)
  rw [R4_add K a q (fun _ => K.one) (powR K q) n, R4_neg K a q (sN K a q) n, one_rec K a q n, qpow_rec K a q n,
    s_rec K a q n]
  lib_ring

end

end ZetaQuartic

#print axioms ZetaQuartic.R4
#print axioms ZetaQuartic.quartic
#print axioms ZetaQuartic.one_rec
#print axioms ZetaQuartic.qpow_rec
#print axioms ZetaQuartic.s_rec
#print axioms ZetaQuartic.R4_add
#print axioms ZetaQuartic.R4_neg
#print axioms ZetaQuartic.count_rec
