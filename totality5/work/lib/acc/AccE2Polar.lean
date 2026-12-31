/-
  lib/acc/AccE2Polar.lean — T46 shared library, P vs NP cell 5' (round 1189, ladder U3 of slice_unc).
  e2 x = C(|x|,2) mod 2 (the second count bit as a Boolean function).
    e2_polar: e2 (x xor a) = e2 x + e2 a + <a,x> + |a||x| (mod 2), so (-1)^e2 shifted by a is (-1)^e2 times the
      character of Mm a = a xor (|a| mod 2)(1,...,1) (ip_M);
    e2_cons, par_cntB_lx, ip_flip, par_cond: the list identities behind it.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXm6Sep
namespace LibAccE2Polar
open LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccXm6Sep

/-- e2(x) = C(|x|, 2) mod 2, the second count bit. -/
def e2 (x : List Bool) : Bool := par (ch2 (cntB x))

theorem e2_cons (b : Bool) (x : List Bool) : e2 (b :: x) = xor (b && par (cntB x)) (e2 x) := by
  unfold e2
  cases b
  · show par (ch2 (cntB x)) = xor false (par (ch2 (cntB x))); cases par (ch2 (cntB x)) <;> rfl
  · show par (ch2 (cntB x) + cntB x) = xor (par (cntB x)) (par (ch2 (cntB x)))
    rw [par_add]; cases par (ch2 (cntB x)) <;> cases par (cntB x) <;> rfl

theorem par_cntB_lx : ∀ (x a : List Bool), x.length = a.length →
    par (cntB (lx x a)) = xor (par (cntB x)) (par (cntB a))
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | b :: x, c :: a, h => by
    have ih := par_cntB_lx x a (Nat.succ.inj h)
    show par (cond (xor b c) (cntB (lx x a) + 1) (cntB (lx x a))) =
      xor (par (cond b (cntB x + 1) (cntB x))) (par (cond c (cntB a + 1) (cntB a)))
    cases b <;> cases c
    · exact ih
    · show (!par (cntB (lx x a))) = xor (par (cntB x)) (!par (cntB a))
      rw [ih]; cases par (cntB x) <;> cases par (cntB a) <;> rfl
    · show (!par (cntB (lx x a))) = xor (!par (cntB x)) (par (cntB a))
      rw [ih]; cases par (cntB x) <;> cases par (cntB a) <;> rfl
    · show par (cntB (lx x a)) = xor (!par (cntB x)) (!par (cntB a))
      rw [ih]; cases par (cntB x) <;> cases par (cntB a) <;> rfl

theorem par_cond (c : Bool) (k : Nat) : par (cond c (k + 1) k) = xor c (par k) := by
  cases c
  · show par k = xor false (par k); generalize par k = p; cases p <;> rfl
  · show (!par k) = xor true (par k); generalize par k = p; cases p <;> rfl

/-- The involution M a = a xor (|a| mod 2) * (1, ..., 1). -/
def flipAll : List Bool → List Bool
  | [] => []
  | b :: a => (!b) :: flipAll a

def Mm (a : List Bool) : List Bool := cond (par (cntB a)) (flipAll a) a

/-- <x, a> mod 2. -/
theorem ip_flip : ∀ (a x : List Bool), a.length = x.length →
    ip (flipAll a) x = xor (ip a x) (par (cntB x))
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | b :: a, c :: x, h => by
    have ih := ip_flip a x (Nat.succ.inj h)
    show pxor ((!b) && c) (ip (flipAll a) x) = xor (pxor (b && c) (ip a x)) (par (cond c (cntB x + 1) (cntB x)))
    rw [ih, par_cond]
    generalize ip a x = p
    generalize par (cntB x) = q
    cases b <;> cases c <;> cases p <;> cases q <;> rfl

theorem ip_M (a x : List Bool) (h : a.length = x.length) :
    ip (Mm a) x = xor (ip a x) (par (cntB a) && par (cntB x)) := by
  unfold Mm
  cases hp : par (cntB a)
  · show ip a x = xor (ip a x) false; cases ip a x <;> rfl
  · show ip (flipAll a) x = xor (ip a x) (par (cntB x))
    exact ip_flip a x h

/-- **Polar identity.** e2(x xor a) = e2 x + e2 a + <x,a> + |x||a| (mod 2). -/
theorem e2_polar : ∀ (x a : List Bool), x.length = a.length →
    e2 (lx x a) = xor (xor (e2 x) (e2 a)) (xor (ip a x) (par (cntB a) && par (cntB x)))
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | b :: x, c :: a, h => by
    have hl := Nat.succ.inj h
    have ih := e2_polar x a hl
    show e2 (xor b c :: lx x a) = xor (xor (e2 (b :: x)) (e2 (c :: a)))
      (xor (pxor (c && b) (ip a x)) (par (cond c (cntB a + 1) (cntB a)) && par (cond b (cntB x + 1) (cntB x))))
    rw [e2_cons, e2_cons, e2_cons, ih, par_cntB_lx x a hl, par_cond, par_cond]
    generalize e2 x = p
    generalize e2 a = q
    generalize ip a x = r
    generalize par (cntB x) = u
    generalize par (cntB a) = v
    cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> cases u <;> cases v <;> rfl

end LibAccE2Polar

#print axioms LibAccE2Polar.e2_polar
#print axioms LibAccE2Polar.e2_cons
#print axioms LibAccE2Polar.par_cntB_lx
#print axioms LibAccE2Polar.ip_flip
#print axioms LibAccE2Polar.ip_M
#print axioms LibAccE2Polar.par_cond
