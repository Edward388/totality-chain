/-
  ym/TwCirc — T45, CL1-b3 (Band0, region of BandP, step 47m-15r): a twisted ring cut into two rings of half the length, without error in the rational numbers.
  f = a + i b is a complex function on the numbers with f_{x + 2m} = z² f_x, z = c + i s, and **c² + s² = 1** with c, s rational.  Put g_x = f_x + σ z̄ f_{x+m}, σ = ± 1.
    tw      g_{x+m} = σ z g_x: the two halves are rings of length m with the twists z and − z
    half    Σ_{x<m} |g⁺_x|² + |g⁻_x|² = 2 Σ_{x<2m} |f_x|²
    halfd   the same for the differences: **the form of the ring is half the sum of the forms of the two halves**
    back    f_x = (g⁺_x + g⁻_x) / 2, written without the division
    last    on a ring of length 1 with the twist w the form is |w − 1|² |f_0|²
  Repeated for the length 2^j this gives an orthogonal basis; the square roots of the twists are not rational, and the error of replacing a twist by a near one is
  not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RootPiv

namespace TwCirc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open PivFun (su)
open ModeSum (su_ext su_add su_mul)
open BoxPiv (su_spl)

/-- |a + i b|² -/
def n2 (a b : Q) : Q := ratR.add (ratR.mul a a) (ratR.mul b b)

theorem eq_of_sub (a b : Q) (h : ratR.add a (ratR.neg b) = ratR.zero) : a = b := by
  have e : a = ratR.add (ratR.add a (ratR.neg b)) b := by lib_ring
  rw [h] at e
  exact e.trans (by lib_ring)

section
variable (c s σ : Q) (m : Nat) (a b : Nat → Q)

/-- the real and the imaginary part of f_x + σ z̄ f_{x+m} -/
def gr (x : Nat) : Q := ratR.add (a x) (ratR.mul σ (ratR.add (ratR.mul c (a (x + m))) (ratR.mul s (b (x + m)))))
def gi (x : Nat) : Q := ratR.add (b x) (ratR.mul σ (ratR.add (ratR.mul c (b (x + m))) (ratR.neg (ratR.mul s (a (x + m))))))

variable (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one)

include h in
/-- **the twist of a half** -/
theorem tw (hσ : ratR.mul σ σ = ratR.one)
    (ta : ∀ x, a (x + m + m) = ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (a x)) (ratR.neg (ratR.mul (ratR.mul (ratR.add c c) s) (b x))))
    (tb : ∀ x, b (x + m + m) = ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) (b x)) (ratR.mul (ratR.mul (ratR.add c c) s) (a x))) (x : Nat) :
    gr c s σ m a b (x + m) = ratR.mul σ (ratR.add (ratR.mul c (gr c s σ m a b x)) (ratR.neg (ratR.mul s (gi c s σ m a b x)))) ∧
    gi c s σ m a b (x + m) = ratR.mul σ (ratR.add (ratR.mul c (gi c s σ m a b x)) (ratR.mul s (gr c s σ m a b x))) := by
  unfold gr gi
  rw [ta, tb]
  generalize a (x + m) = p'
  generalize b (x + m) = q'
  generalize a x = p
  generalize b x = q
  constructor
  · have e : ratR.add (ratR.add p' (ratR.mul σ (ratR.add (ratR.mul c (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) p) (ratR.neg (ratR.mul (ratR.mul (ratR.add c c) s) q)))) (ratR.mul s (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) q) (ratR.mul (ratR.mul (ratR.add c c) s) p))))))
        (ratR.neg (ratR.mul σ (ratR.add (ratR.mul c (ratR.add p (ratR.mul σ (ratR.add (ratR.mul c p') (ratR.mul s q'))))) (ratR.neg (ratR.mul s (ratR.add q (ratR.mul σ (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p')))))))))) =
        ratR.add (ratR.mul σ (ratR.mul (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.neg ratR.one)) (ratR.add (ratR.mul c p) (ratR.neg (ratR.mul s q)))))
          (ratR.mul p' (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul σ σ) (ratR.add (ratR.mul c c) (ratR.mul s s)))))) := by lib_ring
    rw [h, hσ] at e
    refine eq_of_sub _ _ (e.trans ?_)
    lib_ring
  · have e : ratR.add (ratR.add q' (ratR.mul σ (ratR.add (ratR.mul c (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) q) (ratR.mul (ratR.mul (ratR.add c c) s) p))) (ratR.neg (ratR.mul s (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul s s))) p) (ratR.neg (ratR.mul (ratR.mul (ratR.add c c) s) q))))))))
        (ratR.neg (ratR.mul σ (ratR.add (ratR.mul c (ratR.add q (ratR.mul σ (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p')))))) (ratR.mul s (ratR.add p (ratR.mul σ (ratR.add (ratR.mul c p') (ratR.mul s q')))))))) =
        ratR.add (ratR.mul σ (ratR.mul (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.neg ratR.one)) (ratR.add (ratR.mul c q) (ratR.mul s p))))
          (ratR.mul q' (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul σ σ) (ratR.add (ratR.mul c c) (ratR.mul s s)))))) := by lib_ring
    rw [h, hσ] at e
    refine eq_of_sub _ _ (e.trans ?_)
    lib_ring

include h in
/-- **the square of the length** -/
theorem half : ratR.add (su m (fun x => n2 (gr c s ratR.one m a b x) (gi c s ratR.one m a b x))) (su m (fun x => n2 (gr c s (ratR.neg ratR.one) m a b x) (gi c s (ratR.neg ratR.one) m a b x))) =
    ratR.mul (ratR.add ratR.one ratR.one) (su (m + m) (fun x => n2 (a x) (b x))) := by
  rw [su_spl, ← su_add, ← su_add, ← su_mul]
  refine su_ext m _ _ (fun x _ => ?_)
  unfold n2 gr gi
  rw [Nat.add_comm m x]
  generalize a (x + m) = p'
  generalize b (x + m) = q'
  generalize a x = p
  generalize b x = q
  have e : ratR.add (ratR.add (ratR.mul (ratR.add p (ratR.mul ratR.one (ratR.add (ratR.mul c p') (ratR.mul s q')))) (ratR.add p (ratR.mul ratR.one (ratR.add (ratR.mul c p') (ratR.mul s q')))))
        (ratR.mul (ratR.add q (ratR.mul ratR.one (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p'))))) (ratR.add q (ratR.mul ratR.one (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p')))))))
      (ratR.add (ratR.mul (ratR.add p (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c p') (ratR.mul s q')))) (ratR.add p (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c p') (ratR.mul s q')))))
        (ratR.mul (ratR.add q (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p'))))) (ratR.add q (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c q') (ratR.neg (ratR.mul s p'))))))) =
      ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.add (ratR.mul p' p') (ratR.mul q' q'))) (ratR.add (ratR.mul p p) (ratR.mul q q))) := by lib_ring
  rw [e, h, ratR.one_mul]

/-- the difference -/
def df (u : Nat → Q) (x : Nat) : Q := ratR.add (u (x + 1)) (ratR.neg (u x))

theorem gr_d (x : Nat) : df (gr c s σ m a b) x = gr c s σ m (df a) (df b) x := by
  unfold df gr
  dsimp only
  have e : x + 1 + m = x + m + 1 := by lib_nat
  rw [e]
  generalize a (x + m + 1) = u1
  generalize a (x + m) = u2
  generalize b (x + m + 1) = v1
  generalize b (x + m) = v2
  generalize a (x + 1) = u3
  generalize a x = u4
  lib_ring

theorem gi_d (x : Nat) : df (gi c s σ m a b) x = gi c s σ m (df a) (df b) x := by
  unfold df gi
  dsimp only
  have e : x + 1 + m = x + m + 1 := by lib_nat
  rw [e]
  generalize a (x + m + 1) = u1
  generalize a (x + m) = u2
  generalize b (x + m + 1) = v1
  generalize b (x + m) = v2
  generalize b (x + 1) = u3
  generalize b x = u4
  lib_ring

/-- the form of a ring of length m -/
def en (m : Nat) (a b : Nat → Q) : Q := su m (fun x => n2 (df a x) (df b x))

include h in
/-- **the form of the ring** -/
theorem halfd : ratR.add (en m (gr c s ratR.one m a b) (gi c s ratR.one m a b)) (en m (gr c s (ratR.neg ratR.one) m a b) (gi c s (ratR.neg ratR.one) m a b)) =
    ratR.mul (ratR.add ratR.one ratR.one) (en (m + m) a b) := by
  have e : ∀ σ, en m (gr c s σ m a b) (gi c s σ m a b) = su m (fun x => n2 (gr c s σ m (df a) (df b) x) (gi c s σ m (df a) (df b) x)) := fun σ =>
    su_ext m _ _ (fun x _ => by rw [gr_d, gi_d])
  rw [e, e]
  exact half c s m (df a) (df b) h

theorem back (x : Nat) : ratR.add (gr c s ratR.one m a b x) (gr c s (ratR.neg ratR.one) m a b x) = ratR.mul (ratR.add ratR.one ratR.one) (a x) ∧
    ratR.add (gi c s ratR.one m a b x) (gi c s (ratR.neg ratR.one) m a b x) = ratR.mul (ratR.add ratR.one ratR.one) (b x) := by
  unfold gr gi
  generalize a (x + m) = p'
  generalize b (x + m) = q'
  generalize a x = p
  generalize b x = q
  constructor
  · lib_ring
  · lib_ring

/-- **a ring of length 1** -/
theorem last (ta : a 1 = ratR.add (ratR.mul c (a 0)) (ratR.neg (ratR.mul s (b 0)))) (tb : b 1 = ratR.add (ratR.mul c (b 0)) (ratR.mul s (a 0))) :
    en 1 a b = ratR.mul (n2 (ratR.add c (ratR.neg ratR.one)) s) (n2 (a 0) (b 0)) := by
  show ratR.add (ratR.add (ratR.mul (ratR.add (a 1) (ratR.neg (a 0))) (ratR.add (a 1) (ratR.neg (a 0)))) (ratR.mul (ratR.add (b 1) (ratR.neg (b 0))) (ratR.add (b 1) (ratR.neg (b 0))))) ratR.zero = _
  unfold n2
  rw [ta, tb]
  generalize a 0 = p
  generalize b 0 = q
  lib_ring
end

end TwCirc
#print axioms TwCirc.eq_of_sub
#print axioms TwCirc.tw
#print axioms TwCirc.half
#print axioms TwCirc.gr_d
#print axioms TwCirc.gi_d
#print axioms TwCirc.halfd
#print axioms TwCirc.back
#print axioms TwCirc.last
