/-
  lib/SU2ChiConv.lean — T46 shared library: the t-derivatives of the SU(2) characters chi_n = chi_n(t, 1) as
  convolutions of characters, over any commutative ring.
    cv, cv_rec        cv f n m = Σ_(i+j=n) chi_i f(m+j);  cv f (n+2) m = t cv f (n+1) m − cv f n m + f(n+2+m)
    dchi_conv         dchi_(n+1) = Σ_(i+j=n) chi_i chi_j
    ddchi_conv        ddchi_(n+2) = 2 Σ_(i+j=n) chi_i dchi_(j+1)
    conv_at2          at t = 2: 6 Σ_(i+j=n) (i+1)(j+1) = (n+1)(n+2)(n+3)
    ddchi_at2         at t = 2: 60 ddchi_(n+1) = n(n+1)(n+2)(n+3)(n+4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2ChiODE
import lib.RingZ

namespace LibSU2ChiConv
open DetChain LibRing LibSU2Char LibSU2Level LibSU2ChiODE

variable {R : Type} (K : CRing R) (t : R)

/-- cv f n m = Σ_(i+j=n) chi_i f(m+j). -/
def cv (f : Nat → R) : Nat → Nat → R
  | 0 => fun m => K.mul (chi K t K.one 0) (f m)
  | n + 1 => fun m => K.add (K.mul (chi K t K.one (n + 1)) (f m)) (cv f n (m + 1))

theorem cv_succ (f : Nat → R) (n m : Nat) : cv K t f (n + 1) m = K.add (K.mul (chi K t K.one (n + 1)) (f m)) (cv K t f n (m + 1)) := rfl

/-- **cv f (n+2) m = t cv f (n+1) m − cv f n m + f(n+2+m).** -/
theorem cv_rec (f : Nat → R) : ∀ n m,
    cv K t f (n + 2) m = K.add (K.add (K.mul t (cv K t f (n + 1) m)) (K.neg (cv K t f n m))) (f (n + 2 + m))
  | 0, m => by
    show K.add (K.mul (chi K t K.one 2) (f m)) (K.add (K.mul (chi K t K.one 1) (f (m + 1))) (K.mul (chi K t K.one 0) (f (m + 1 + 1))))
      = K.add (K.add (K.mul t (K.add (K.mul (chi K t K.one 1) (f m)) (K.mul (chi K t K.one 0) (f (m + 1))))) (K.neg (K.mul (chi K t K.one 0) (f m))))
        (f (0 + 2 + m))
    have r2 : chi K t K.one 2 = K.add (K.mul t t) (K.neg K.one) := by
      show chi K t K.one (0 + 2) = _
      rw [rec1, chi_one, chi_zero]
    rw [show 0 + 2 + m = m + 1 + 1 by lib_nat, r2, chi_one, chi_zero]
    generalize f m = a; generalize f (m + 1) = b; generalize f (m + 1 + 1) = c
    lib_ring
  | n + 1, m => by
    have e1 : cv K t f (n + 1 + 2) m = K.add (K.mul (chi K t K.one (n + 1 + 2)) (f m)) (cv K t f (n + 2) (m + 1)) := rfl
    have e2 : cv K t f (n + 1 + 1) m = K.add (K.mul (chi K t K.one (n + 2)) (f m)) (cv K t f (n + 1) (m + 1)) := rfl
    have e3 : cv K t f (n + 1) m = K.add (K.mul (chi K t K.one (n + 1)) (f m)) (cv K t f n (m + 1)) := rfl
    have ih := cv_rec f n (m + 1)
    have r := rec1 K t (n + 1)
    rw [e1, e2, e3, ih, r, show n + 2 + (m + 1) = n + 1 + 2 + m by lib_nat, show n + 1 + 1 = n + 2 from rfl]
    generalize chi K t K.one (n + 2) = c2; generalize chi K t K.one (n + 1) = c1
    generalize cv K t f (n + 1) (m + 1) = A; generalize cv K t f n (m + 1) = B
    generalize f m = x; generalize f (n + 1 + 2 + m) = y
    lib_ring

theorem dconv_pair : ∀ n, dchi K t (n + 1) = cv K t (chi K t K.one) n 0
    ∧ dchi K t (n + 1 + 1) = cv K t (chi K t K.one) (n + 1) 0
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.one = K.mul (chi K t K.one 0) (chi K t K.one 0)
      rw [chi_zero]; lib_ring
    · show K.add (K.add (chi K t K.one 1) (K.mul t K.one)) (K.neg K.zero)
        = K.add (K.mul (chi K t K.one 1) (chi K t K.one 0)) (K.mul (chi K t K.one 0) (chi K t K.one (0 + 1)))
      rw [show 0 + 1 = 1 from rfl, chi_one, chi_zero]; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := dconv_pair n
    refine ⟨h1, ?_⟩
    rw [show n + 1 + 1 + 1 = (n + 1) + 2 from rfl, dchi_rec, h1, show n + 1 + 1 = n + 2 from rfl, cv_rec, ← h0,
      show n + 1 = n + 1 from rfl]
    rw [show (n + 1) + 1 = n + 2 from rfl] at h1
    rw [← h1, show n + 2 + 0 = n + 2 from rfl, show dchi K t (n + 2) = dchi K t (n + 1 + 1) from rfl]
    generalize chi K t K.one (n + 2) = a; generalize dchi K t (n + 1 + 1) = b; generalize dchi K t (n + 1) = c; lib_ring

/-- **dchi_(n+1) = Σ_(i+j=n) chi_i chi_j.** -/
theorem dchi_conv (n : Nat) : dchi K t (n + 1) = cv K t (chi K t K.one) n 0 := (dconv_pair K t n).1

theorem ddconv_pair : ∀ n,
    ddchi K t (n + 2) = K.mul (K.add K.one K.one) (cv K t (fun j => dchi K t (j + 1)) n 0)
    ∧ ddchi K t (n + 1 + 2) = K.mul (K.add K.one K.one) (cv K t (fun j => dchi K t (j + 1)) (n + 1) 0)
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add (K.add (K.mul (K.add K.one K.one) K.one) (K.mul t K.zero)) (K.neg K.zero)
        = K.mul (K.add K.one K.one) (K.mul (chi K t K.one 0) K.one)
      rw [chi_zero]; lib_ring
    · show K.add (K.add (K.mul (K.add K.one K.one) (dchi K t 2)) (K.mul t (ddchi K t 2))) (K.neg (ddchi K t 1))
        = K.mul (K.add K.one K.one) (K.add (K.mul (chi K t K.one 1) (dchi K t 1)) (K.mul (chi K t K.one 0) (dchi K t 2)))
      have d2 : dchi K t 2 = K.add (K.add t (K.mul t K.one)) (K.neg K.zero) := by
        show K.add (K.add (chi K t K.one 1) (K.mul t K.one)) (K.neg K.zero) = _
        rw [chi_one]
      have dd2 : ddchi K t 2 = K.add (K.add (K.mul (K.add K.one K.one) K.one) (K.mul t K.zero)) (K.neg K.zero) := rfl
      have dd1 : ddchi K t 1 = K.zero := rfl
      have d1 : dchi K t 1 = K.one := rfl
      rw [d2, dd2, dd1, d1, chi_one, chi_zero]; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := ddconv_pair n
    refine ⟨h1, ?_⟩
    rw [show n + 1 + 1 + 2 = (n + 2) + 2 from rfl, ddchi_rec, show n + 2 + 1 = n + 1 + 2 from rfl, h1, h0,
      show n + 1 + 1 = n + 2 from rfl, cv_rec]
    show _ = K.mul (K.add K.one K.one) (K.add (K.add (K.mul t (cv K t (fun j => dchi K t (j + 1)) (n + 1) 0))
      (K.neg (cv K t (fun j => dchi K t (j + 1)) n 0))) (dchi K t (n + 2 + 0 + 1)))
    rw [show n + 2 + 0 + 1 = n + 2 + 1 from rfl]
    generalize cv K t (fun j => dchi K t (j + 1)) (n + 1) 0 = A; generalize cv K t (fun j => dchi K t (j + 1)) n 0 = B
    generalize dchi K t (n + 2 + 1) = D; lib_ring

/-- **ddchi_(n+2) = 2 Σ_(i+j=n) chi_i dchi_(j+1).** -/
theorem ddchi_conv (n : Nat) : ddchi K t (n + 2) = K.mul (K.add K.one K.one) (cv K t (fun j => dchi K t (j + 1)) n 0) :=
  (ddconv_pair K t n).1

/-- **At t = 2: 6 Σ_(i+j=n) (i+1)(j+1) = (n+1)(n+2)(n+3).** -/
theorem conv_at2 (n : Nat) :
    K.mul (castN K 6) (cv K (castN K 2) (chi K (castN K 2) K.one) n 0) = K.mul (K.mul (castN K (n + 1)) (castN K (n + 2))) (castN K (n + 3)) := by
  rw [← dchi_conv, dchi_at2]

theorem cadd (n : Nat) : ∀ j, castN K (n + j) = K.add (castN K n) (castN K j)
  | 0 => by show castN K n = K.add (castN K n) K.zero; lib_ring
  | j + 1 => by
    show K.add K.one (castN K (n + j)) = K.add (castN K n) (K.add K.one (castN K j))
    rw [cadd n j]; lib_ring

theorem dd_at2_pair : ∀ n,
    K.mul (castN K 10) (K.mul (castN K 6) (ddchi K (castN K 2) (n + 1)))
      = K.mul (K.mul (K.mul (K.mul (castN K n) (castN K (n + 1))) (castN K (n + 2))) (castN K (n + 3))) (castN K (n + 4))
    ∧ K.mul (castN K 10) (K.mul (castN K 6) (ddchi K (castN K 2) (n + 1 + 1)))
      = K.mul (K.mul (K.mul (K.mul (castN K (n + 1)) (castN K (n + 1 + 1))) (castN K (n + 1 + 2))) (castN K (n + 1 + 3))) (castN K (n + 1 + 4))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.mul (castN K 10) (K.mul (castN K 6) K.zero) = K.mul (K.mul (K.mul (K.mul K.zero (castN K 1)) (castN K 2)) (castN K 3)) (castN K 4)
      generalize castN K 10 = w; generalize castN K 6 = a; generalize castN K 1 = b; generalize castN K 2 = c; generalize castN K 3 = d
      generalize castN K 4 = e; lib_ring
    · show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))
            (K.add (K.add (K.mul (K.add K.one K.one) K.one) (K.mul (castN K 2) K.zero)) (K.neg K.zero)))
        = K.mul (K.mul (K.mul (K.mul (K.add K.one K.zero) (K.add K.one (K.add K.one K.zero))) (K.add K.one (K.add K.one (K.add K.one K.zero))))
            (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))
          (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))
      generalize castN K 2 = c; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := dd_at2_pair n
    refine ⟨h1, ?_⟩
    rw [show n + 1 + 1 + 1 = (n + 1) + 2 from rfl, ddchi_rec]
    have dA := dchi_at2 K (n + 1 + 1)
    have key : K.mul (castN K 10) (K.mul (castN K 6) (K.add (K.add (K.mul (K.add K.one K.one) (dchi K (castN K 2) (n + 1 + 1)))
          (K.mul (castN K 2) (ddchi K (castN K 2) (n + 1 + 1)))) (K.neg (ddchi K (castN K 2) (n + 1)))))
        = K.add (K.add (K.mul (K.mul (K.add K.one K.one) (castN K 10)) (K.mul (castN K 6) (dchi K (castN K 2) (n + 1 + 1))))
            (K.mul (castN K 2) (K.mul (castN K 10) (K.mul (castN K 6) (ddchi K (castN K 2) (n + 1 + 1))))))
          (K.neg (K.mul (castN K 10) (K.mul (castN K 6) (ddchi K (castN K 2) (n + 1))))) := by
      generalize castN K 10 = w; generalize castN K 6 = s; generalize castN K 2 = c
      generalize dchi K c (n + 1 + 1) = D; generalize ddchi K c (n + 1 + 1) = A; generalize ddchi K c (n + 1) = B; lib_ring
    rw [key, dA, h1, h0]
    rw [show n + 1 + 1 + 1 = n + 3 from rfl, show n + 1 + 1 + 2 = n + 4 from rfl, show n + 1 + 1 + 3 = n + 5 from rfl,
      show n + 1 + 1 + 4 = n + 6 from rfl, show n + 1 + 4 = n + 5 from rfl, show n + 1 + 3 = n + 4 from rfl,
      show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
    rw [cadd K n 6, cadd K n 5, cadd K n 4, cadd K n 3, cadd K n 2, cadd K n 1]
    generalize castN K n = N
    lib_ringz

/-- **At t = 2: 60 ddchi_(n+1) = n(n+1)(n+2)(n+3)(n+4)** (60 = 10 · 6). -/
theorem ddchi_at2 (n : Nat) :
    K.mul (castN K 10) (K.mul (castN K 6) (ddchi K (castN K 2) (n + 1)))
      = K.mul (K.mul (K.mul (K.mul (castN K n) (castN K (n + 1))) (castN K (n + 2))) (castN K (n + 3))) (castN K (n + 4)) :=
  (dd_at2_pair K n).1

end LibSU2ChiConv

#print axioms LibSU2ChiConv.cv_rec
#print axioms LibSU2ChiConv.dchi_conv
#print axioms LibSU2ChiConv.ddchi_conv
#print axioms LibSU2ChiConv.conv_at2
#print axioms LibSU2ChiConv.ddchi_at2

#print axioms LibSU2ChiConv.cv_succ
#print axioms LibSU2ChiConv.dconv_pair
#print axioms LibSU2ChiConv.ddconv_pair
#print axioms LibSU2ChiConv.cadd
#print axioms LibSU2ChiConv.dd_at2_pair
