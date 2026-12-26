/-
  lang/LocUnit — LGL Shimura step, piece E2 (the canonical map R → R_f). Writing x/1 for the fraction (x, 0):
      (x/1)(y/1) = (x y)/1,  x/1 + y/1 = (x + y)/1                       (hom_mul, hom_add: the map is a ring map)
      (f/1)(1/f) = 1/1                                                      (f_unit: f becomes a unit on D(f))
      x/1 = 0/1  ⇔  f^k x = 0 for some k                                    (ker_iff: the kernel is the f-power torsion)
  with LocEq the equality of fractions of lang/LocEqv.
    hom_mul, hom_add, f_unit, ker_iff
  Lean 4 core plus lang/LocEqv; proofs by hand (lib_ring), no axioms.
-/
import lang.LocEqv

namespace LocUnit

open DetChain LibRing FrobTrace2 FrobBase LocEqv

section
variable {R : Type} (K : CRing R)

theorem hom_mul (f x y : R) : LocEq K f (K.mul x y) (K.mul x y) (0 + 0) 0 :=
  ⟨0, by
    show K.mul K.one (K.add (K.mul (K.mul x y) K.one) (K.neg (K.mul (K.mul x y) (powR K f (0 + 0))))) = K.zero
    show K.mul K.one (K.add (K.mul (K.mul x y) K.one) (K.neg (K.mul (K.mul x y) K.one))) = K.zero
    lib_ring⟩

theorem hom_add (f x y : R) :
    LocEq K f (K.add (K.mul x (powR K f 0)) (K.mul y (powR K f 0))) (K.add x y) (0 + 0) 0 :=
  ⟨0, by
    show K.mul K.one (K.add (K.mul (K.add (K.mul x K.one) (K.mul y K.one)) K.one) (K.neg (K.mul (K.add x y) K.one))) = K.zero
    lib_ring⟩

/-- **f/1 · 1/f = 1/1.** -/
theorem f_unit (f : R) : LocEq K f (K.mul f K.one) K.one (0 + 1) 0 :=
  ⟨0, by
    show K.mul K.one (K.add (K.mul (K.mul f K.one) K.one) (K.neg (K.mul K.one (K.mul f K.one)))) = K.zero
    lib_ring⟩

/-- **x/1 = 0 in R_f iff x is killed by a power of f.** -/
theorem ker_iff (f x : R) :
    (LocEq K f x K.zero 0 0 → Exists fun k : Nat => K.mul (powR K f k) x = K.zero) ∧
    ((Exists fun k : Nat => K.mul (powR K f k) x = K.zero) → LocEq K f x K.zero 0 0) := by
  have e : ∀ k : Nat, K.mul (powR K f k) (K.add (K.mul x (powR K f 0)) (K.neg (K.mul K.zero (powR K f 0))))
      = K.mul (powR K f k) x := fun k => by
    show K.mul (powR K f k) (K.add (K.mul x K.one) (K.neg (K.mul K.zero K.one))) = K.mul (powR K f k) x
    lib_ring
  refine And.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, (e k).symm.trans hk⟩
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, (e k).trans hk⟩

end

end LocUnit

#print axioms LocUnit.hom_mul
#print axioms LocUnit.hom_add
#print axioms LocUnit.f_unit
#print axioms LocUnit.ker_iff
