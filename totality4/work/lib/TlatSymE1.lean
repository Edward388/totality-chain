/-
  lib/TlatSymE1.lean — T46 shared library: the first elementary symmetric sum of the Sym^m root list
  (lib/TlatSymEsym.rts) is the trace of Sym^m, i.e. the h-sum of lib/TlatSymFun and so t_{m+1}(a, d).
    esym_zero     e_0(L) = 1 for every list
    rts_sum       e_1(rts i j) = be^j h_i
    esym_rts_one  e_1(rts m 0) = h_m
    esym_rts_t    e_1(rts m 0) = t_{m+1}(al + be, al be)        (lib/TlatSymFun.tseq_h)
    esym_rts4     for m = 4: e_1 = a^4 - 3a^2 d + d^2           (the coefficient of lib/TlatSym4.e1_val)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymEsym
import lib.TlatSymFun

namespace LibTlatSymE1
open DetChain LibRing LibNewton LibTlatUpClosed LibTlatSymEsym LibTlatSymFun

section
variable {V : Type} (K : CRing V)

theorem esym_zero : ∀ L : List V, esym K L 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

/-- **The sum of the roots from al^i be^j down.** -/
theorem rts_sum (al be : V) : ∀ (i j : Nat),
    esym K (rts K al be i j) 1 = K.mul (LibTlatUpPow.pw K be j) (hsum K al be i)
  | 0, j => by
    show K.add (esym K ([] : List V) 1) (K.mul (LibTlatUpPow.pw K be j) (esym K ([] : List V) 0))
      = K.mul (LibTlatUpPow.pw K be j) K.one
    show K.add K.zero (K.mul (LibTlatUpPow.pw K be j) K.one) = _
    lib_ring
  | i + 1, j => by
    show K.add (esym K (rts K al be i (j + 1)) 1)
        (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
          (esym K (rts K al be i (j + 1)) 0))
      = K.mul (LibTlatUpPow.pw K be j)
          (K.add (K.mul be (hsum K al be i)) (LibTlatUpPow.pw K al (i + 1)))
    rw [rts_sum al be i (j + 1), esym_zero K (rts K al be i (j + 1))]
    show K.add (K.mul (K.mul (LibTlatUpPow.pw K be j) be) (hsum K al be i))
        (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) K.one) = _
    lib_ring

/-- **The trace of Sym^m as a symmetric sum of its roots.** -/
theorem esym_rts_one (al be : V) (m : Nat) :
    esym K (rts K al be m 0) 1 = hsum K al be m := by
  rw [rts_sum K al be m 0]
  show K.mul K.one (hsum K al be m) = _
  lib_ring

/-- **The same sum as the Hecke value t_{m+1}.** -/
theorem esym_rts_t (al be : V) (m : Nat) :
    esym K (rts K al be m 0) 1 = tseq K (K.add al be) (K.mul al be) (m + 1) := by
  rw [esym_rts_one K al be m, tseq_h K al be m]

/-- **m = 4: the coefficient e_1 of lib/TlatSym4.** -/
theorem esym_rts4 (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    esym K (rts K al be 4 0) 1
      = K.add (K.add (K.mul (K.mul (K.mul a a) a) a)
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul a a) d)))) (K.mul d d) := by
  have q1 : hsum K al be 1 = K.add (K.mul be (hsum K al be 0)) (LibTlatUpPow.pw K al 1) := rfl
  have q2 : hsum K al be 2 = K.add (K.mul be (hsum K al be 1)) (LibTlatUpPow.pw K al 2) := rfl
  have q3 : hsum K al be 3 = K.add (K.mul be (hsum K al be 2)) (LibTlatUpPow.pw K al 3) := rfl
  have q4 : hsum K al be 4 = K.add (K.mul be (hsum K al be 3)) (LibTlatUpPow.pw K al 4) := rfl
  have q0 : hsum K al be 0 = K.one := rfl
  have p1 : LibTlatUpPow.pw K al 1 = K.mul K.one al := rfl
  have p2 : LibTlatUpPow.pw K al 2 = K.mul (K.mul K.one al) al := rfl
  have p3 : LibTlatUpPow.pw K al 3 = K.mul (K.mul (K.mul K.one al) al) al := rfl
  have p4 : LibTlatUpPow.pw K al 4 = K.mul (K.mul (K.mul (K.mul K.one al) al) al) al := rfl
  rw [esym_rts_one K al be 4, ha, hd, q4, q3, q2, q1, q0, p1, p2, p3, p4]
  lib_ring
end

end LibTlatSymE1

#print axioms LibTlatSymE1.esym_zero
#print axioms LibTlatSymE1.rts_sum
#print axioms LibTlatSymE1.esym_rts_one
#print axioms LibTlatSymE1.esym_rts_t
#print axioms LibTlatSymE1.esym_rts4
