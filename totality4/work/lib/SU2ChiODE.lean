/-
  lib/SU2ChiODE.lean — T46 shared library: formal t-derivatives of the SU(2) characters chi_n = chi_n(t, 1)
  (Chebyshev U_n(t/2)) and the Casimir (Laplace-Beltrami) differential equation, over any commutative ring.
    dchi, dchi_rec      dchi_0 = 0, dchi_1 = 1, dchi_(n+2) = chi_(n+1) + t dchi_(n+1) − dchi_n   (derivative of the recursion)
    ddchi, ddchi_rec    ddchi_0 = ddchi_1 = 0, ddchi_(n+2) = 2 dchi_(n+1) + t ddchi_(n+1) − ddchi_n
    d_rel               (t^2 − 4) dchi_(n+1) = (n+1) t chi_(n+1) − 2 (n+2) chi_n
    ode                 (4 − t^2) ddchi_n − 3 t dchi_n + n (n+2) chi_n = 0     (Casimir eigenvalue n(n+2))
    chi_at2, dchi_at2   at t = 2: chi_n = n + 1 and 6 dchi_n = n (n+1) (n+2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2Level

namespace LibSU2ChiODE
open DetChain LibRing LibSU2Char LibSU2Level

variable {R : Type} (K : CRing R) (t : R)

def dd : Nat → R × R
  | 0 => (K.zero, K.one)
  | n + 1 => ((dd n).2, K.add (K.add (chi K t K.one (n + 1)) (K.mul t (dd n).2)) (K.neg (dd n).1))

/-- formal derivative d chi_n / dt. -/
def dchi (n : Nat) : R := (dd K t n).1

theorem dchi_rec (n : Nat) :
    dchi K t (n + 2) = K.add (K.add (chi K t K.one (n + 1)) (K.mul t (dchi K t (n + 1)))) (K.neg (dchi K t n)) := rfl

def ee : Nat → R × R
  | 0 => (K.zero, K.zero)
  | n + 1 => ((ee n).2, K.add (K.add (K.mul (K.add K.one K.one) (dchi K t (n + 1))) (K.mul t (ee n).2)) (K.neg (ee n).1))

/-- formal second derivative d^2 chi_n / dt^2. -/
def ddchi (n : Nat) : R := (ee K t n).1

theorem ddchi_rec (n : Nat) :
    ddchi K t (n + 2) = K.add (K.add (K.mul (K.add K.one K.one) (dchi K t (n + 1))) (K.mul t (ddchi K t (n + 1)))) (K.neg (ddchi K t n)) := rfl

theorem d_pair : ∀ n,
    K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1))
      = K.add (K.mul (K.mul (castN K (n + 1)) t) (chi K t K.one (n + 1))) (K.neg (K.mul (K.mul (castN K 2) (castN K (n + 2))) (chi K t K.one n)))
    ∧ K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1 + 1))
      = K.add (K.mul (K.mul (castN K (n + 1 + 1)) t) (chi K t K.one (n + 1 + 1))) (K.neg (K.mul (K.mul (castN K 2) (castN K (n + 1 + 2))) (chi K t K.one (n + 1))))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) K.one
        = K.add (K.mul (K.mul (K.add K.one K.zero) t) (chi K t K.one 1))
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one K.zero))) (chi K t K.one 0)))
      rw [chi_one, chi_zero]; lib_ring
    · show K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))
          (K.add (K.add (chi K t K.one 1) (K.mul t K.one)) (K.neg K.zero))
        = K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) t) (chi K t K.one (0 + 2)))
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (K.add K.one K.zero)))) (chi K t K.one 1)))
      rw [rec1, chi_one, chi_zero]; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := d_pair n
    refine ⟨h1, ?_⟩
    have key : K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1 + 1 + 1))
        = K.add (K.add (K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (chi K t K.one (n + 1 + 1)))
            (K.mul t (K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1 + 1)))))
          (K.neg (K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1)))) := by
      show K.mul _ (K.add (K.add (chi K t K.one (n + 1 + 1)) (K.mul t (dchi K t (n + 1 + 1)))) (K.neg (dchi K t (n + 1)))) = _
      generalize chi K t K.one (n + 1 + 1) = a; generalize dchi K t (n + 1 + 1) = b; generalize dchi K t (n + 1) = c
      generalize K.add (K.mul t t) (K.neg (castN K 4)) = q; lib_ring
    rw [key, h1, h0]
    have r0 : chi K t K.one (n + 1 + 1) = K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)) := rec1 K t n
    have r1 : chi K t K.one (n + 1 + 1 + 1) = K.add (K.mul t (chi K t K.one (n + 1 + 1))) (K.neg (chi K t K.one (n + 1))) := rec1 K t (n + 1)
    rw [r1, r0]
    show K.add (K.add (K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))
          (K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n))))
        (K.mul t (K.add (K.mul (K.mul (K.add K.one (K.add K.one (castN K n))) t) (K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n))))
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (K.add K.one (castN K n))))) (chi K t K.one (n + 1)))))))
      (K.neg (K.add (K.mul (K.mul (K.add K.one (castN K n)) t) (chi K t K.one (n + 1)))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (castN K n)))) (chi K t K.one n)))))
      = K.add (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one (castN K n)))) t)
          (K.add (K.mul t (K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)))) (K.neg (chi K t K.one (n + 1)))))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K n))))))
          (K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)))))
    generalize chi K t K.one (n + 1) = a; generalize chi K t K.one n = b; generalize castN K n = N
    lib_ring

/-- **(t^2 − 4) dchi_(n+1) = (n+1) t chi_(n+1) − 2 (n+2) chi_n.** -/
theorem d_rel (n : Nat) :
    K.mul (K.add (K.mul t t) (K.neg (castN K 4))) (dchi K t (n + 1))
      = K.add (K.mul (K.mul (castN K (n + 1)) t) (chi K t K.one (n + 1))) (K.neg (K.mul (K.mul (castN K 2) (castN K (n + 2))) (chi K t K.one n))) :=
  (d_pair K t n).1

/-- the Casimir expression (4 − t^2) ddchi_n − 3 t dchi_n + n (n+2) chi_n. -/
def cas (n : Nat) : R :=
  K.add (K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) (ddchi K t n)) (K.neg (K.mul (K.mul (castN K 3) t) (dchi K t n))))
    (K.mul (K.mul (castN K n) (K.add (castN K n) (castN K 2))) (chi K t K.one n))

theorem ode_pair : ∀ n, cas K t n = K.zero ∧ cas K t (n + 1) = K.zero
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add (K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) K.zero) (K.neg (K.mul (K.mul (castN K 3) t) K.zero)))
        (K.mul (K.mul K.zero (K.add K.zero (castN K 2))) (chi K t K.one 0)) = K.zero
      generalize castN K 4 = a; generalize castN K 3 = b; generalize castN K 2 = c; generalize chi K t K.one 0 = x; lib_ring
    · show K.add (K.add (K.mul (K.add (castN K 4) (K.neg (K.mul t t))) K.zero) (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) K.one)))
        (K.mul (K.mul (K.add K.one K.zero) (K.add (K.add K.one K.zero) (K.add K.one (K.add K.one K.zero)))) (chi K t K.one 1)) = K.zero
      rw [chi_one]; generalize castN K 4 = a; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := ode_pair n
    refine ⟨h1, ?_⟩
    have hd := d_rel K t n
    have r0 : chi K t K.one (n + 1 + 1) = K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)) := rec1 K t n
    have u0 : cas K t n = K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) (ddchi K t n))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) (dchi K t n))))
        (K.mul (K.mul (castN K n) (K.add (castN K n) (K.add K.one (K.add K.one K.zero)))) (chi K t K.one n)) := rfl
    have u1 : cas K t (n + 1) = K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) (ddchi K t (n + 1)))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) (dchi K t (n + 1)))))
        (K.mul (K.mul (K.add K.one (castN K n)) (K.add (K.add K.one (castN K n)) (K.add K.one (K.add K.one K.zero)))) (chi K t K.one (n + 1))) := rfl
    have u2 : cas K t (n + 1 + 1) = K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t)))
          (K.add (K.add (K.mul (K.add K.one K.one) (dchi K t (n + 1))) (K.mul t (ddchi K t (n + 1)))) (K.neg (ddchi K t n))))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t)
          (K.add (K.add (chi K t K.one (n + 1)) (K.mul t (dchi K t (n + 1)))) (K.neg (dchi K t n))))))
        (K.mul (K.mul (K.add K.one (K.add K.one (castN K n))) (K.add (K.add K.one (K.add K.one (castN K n))) (K.add K.one (K.add K.one K.zero))))
          (chi K t K.one (n + 1 + 1))) := rfl
    have hd' : K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (dchi K t (n + 1))
        = K.add (K.mul (K.mul (K.add K.one (castN K n)) t) (chi K t K.one (n + 1)))
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (castN K n)))) (chi K t K.one n))) := hd
    rw [u0] at h0
    rw [u1] at h1
    rw [u2, r0]
    generalize ddchi K t (n + 1) = A1 at h1 ⊢; generalize ddchi K t n = A0 at h0 ⊢
    generalize dchi K t (n + 1) = D1 at h1 hd' ⊢; generalize dchi K t n = D0 at h0 ⊢
    generalize chi K t K.one (n + 1) = c1 at h1 hd' ⊢; generalize chi K t K.one n = c0 at h0 hd' ⊢
    generalize castN K n = N at h0 h1 hd' ⊢
    have key : K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t)))
          (K.add (K.add (K.mul (K.add K.one K.one) D1) (K.mul t A1)) (K.neg A0)))
        (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) (K.add (K.add c1 (K.mul t D1)) (K.neg D0)))))
        (K.mul (K.mul (K.add K.one (K.add K.one N)) (K.add (K.add K.one (K.add K.one N)) (K.add K.one (K.add K.one K.zero))))
          (K.add (K.mul t c1) (K.neg c0)))
      = K.add (K.add (K.mul t (K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) A1)
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) D1)))
          (K.mul (K.mul (K.add K.one N) (K.add (K.add K.one N) (K.add K.one (K.add K.one K.zero)))) c1)))
        (K.neg (K.add (K.add (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul t t))) A0)
          (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) t) D0)))
          (K.mul (K.mul N (K.add N (K.add K.one (K.add K.one K.zero)))) c0))))
        (K.neg (K.mul (K.add K.one K.one) (K.add (K.mul (K.add (K.mul t t) (K.neg (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) D1)
          (K.neg (K.add (K.mul (K.mul (K.add K.one N) t) c1)
            (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one N))) c0))))))) := by
      lib_ring
    rw [key, h1, h0, hd']
    lib_ring

/-- **Casimir equation: (4 − t^2) chi_n'' − 3 t chi_n' + n (n+2) chi_n = 0.** -/
theorem ode (n : Nat) : cas K t n = K.zero := (ode_pair K t n).1

theorem at2_pair : ∀ n, (chi K (castN K 2) K.one n = castN K (n + 1)
    ∧ K.mul (castN K 6) (dchi K (castN K 2) n) = K.mul (K.mul (castN K n) (castN K (n + 1))) (castN K (n + 2)))
    ∧ (chi K (castN K 2) K.one (n + 1) = castN K (n + 1 + 1)
    ∧ K.mul (castN K 6) (dchi K (castN K 2) (n + 1)) = K.mul (K.mul (castN K (n + 1)) (castN K (n + 1 + 1))) (castN K (n + 1 + 2)))
  | 0 => by
    refine ⟨⟨by show K.one = K.add K.one K.zero; lib_ring, ?_⟩, ⟨?_, ?_⟩⟩
    · show K.mul (castN K 6) K.zero = K.mul (K.mul K.zero (castN K 1)) (castN K 2)
      generalize castN K 6 = a; generalize castN K 1 = b; generalize castN K 2 = c; lib_ring
    · rw [chi_one]
    · show K.mul (castN K 6) K.one = K.mul (K.mul (K.add K.one K.zero) (castN K 2)) (castN K 3)
      show K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) K.one
        = K.mul (K.mul (K.add K.one K.zero) (K.add K.one (K.add K.one K.zero))) (K.add K.one (K.add K.one (K.add K.one K.zero)))
      lib_ring
  | n + 1 => by
    have ⟨⟨c0, d0⟩, ⟨c1, d1⟩⟩ := at2_pair n
    refine ⟨⟨c1, d1⟩, ⟨?_, ?_⟩⟩
    · rw [rec1, c1, c0]
      show K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one (castN K n)))) (K.neg (K.add K.one (castN K n)))
        = K.add K.one (K.add K.one (K.add K.one (castN K n)))
      generalize castN K n = N; lib_ring
    · rw [dchi_rec]
      have e : K.mul (castN K 6) (K.add (K.add (chi K (castN K 2) K.one (n + 1)) (K.mul (castN K 2) (dchi K (castN K 2) (n + 1))))
            (K.neg (dchi K (castN K 2) n)))
          = K.add (K.add (K.mul (castN K 6) (chi K (castN K 2) K.one (n + 1))) (K.mul (castN K 2) (K.mul (castN K 6) (dchi K (castN K 2) (n + 1)))))
            (K.neg (K.mul (castN K 6) (dchi K (castN K 2) n))) := by
        generalize castN K 6 = s; generalize castN K 2 = w; generalize chi K w K.one (n + 1) = x
        generalize dchi K w (n + 1) = y; generalize dchi K w n = z; lib_ring
      rw [e, c1, d1, d0]
      show K.add (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))
            (K.add K.one (K.add K.one (castN K n))))
          (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul (K.mul (K.add K.one (castN K n)) (K.add K.one (K.add K.one (castN K n))))
            (K.add K.one (K.add K.one (K.add K.one (castN K n)))))))
          (K.neg (K.mul (K.mul (castN K n) (K.add K.one (castN K n))) (K.add K.one (K.add K.one (castN K n)))))
        = K.mul (K.mul (K.add K.one (K.add K.one (castN K n))) (K.add K.one (K.add K.one (K.add K.one (castN K n)))))
          (K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K n)))))
      generalize castN K n = N; lib_ring

/-- **At t = 2: chi_n = n + 1.** -/
theorem chi_at2 (n : Nat) : chi K (castN K 2) K.one n = castN K (n + 1) := (at2_pair K n).1.1

/-- **At t = 2: 6 dchi_n = n (n+1) (n+2).** -/
theorem dchi_at2 (n : Nat) : K.mul (castN K 6) (dchi K (castN K 2) n) = K.mul (K.mul (castN K n) (castN K (n + 1))) (castN K (n + 2)) :=
  (at2_pair K n).1.2

end LibSU2ChiODE

#print axioms LibSU2ChiODE.dchi_rec
#print axioms LibSU2ChiODE.ddchi_rec
#print axioms LibSU2ChiODE.d_rel
#print axioms LibSU2ChiODE.ode
#print axioms LibSU2ChiODE.chi_at2
#print axioms LibSU2ChiODE.dchi_at2

#print axioms LibSU2ChiODE.d_pair
#print axioms LibSU2ChiODE.ode_pair
#print axioms LibSU2ChiODE.at2_pair
