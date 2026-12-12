/-
  lib/HeckePowS.lean — T46 shared library (G1482b, agent1 T51): a closed recursion for T_(p^r) on arbitrary sequences.

    S p c a r x    S_0 = a,  S_(r+1)(x) = a(x·p^(r+1)) + [p ∣ x]·c·S_r(x/p)
                   (= Σ_{j ≤ r, p^j ∣ x} c^j a((x/p^j)·p^(r−j)), the classical T_(p^r))
    S_one          S_1 = T_p = hk p c a
    S_rec          T_p S_(r+1) = S_(r+2) + c·S_r            (pointwise, every x, every sequence a)
    S_hkr          S_r = HeckePowOp.hkr p c r a             (the recursively defined T_(p^r))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowOp

namespace LibHeckePowS
open DetChain LibRing LibMod LibHeckeOp LibHeckePowOp

variable {R : Type} (K : CRing R)

def S (p : Nat) (c : R) (a : Nat → R) : Nat → Nat → R
  | 0, x => a x
  | r + 1, x => K.add (a (x * p ^ (r + 1))) (cond (Nat.beq (md p x) 0) (K.mul c (S p c a r (dv p x))) K.zero)

theorem S_one (p : Nat) (c : R) (a : Nat → R) (x : Nat) : S K p c a 1 x = hk K p c a x := by
  show K.add (a (x * p ^ 1)) (cond (Nat.beq (md p x) 0) (K.mul c (a (dv p x))) K.zero)
    = K.add (a (p * x)) (cond (Nat.beq (md p x) 0) (K.mul c (a (dv p x))) K.zero)
  rw [show x * p ^ 1 = p * x by show x * (1 * p) = p * x; lib_nat]

theorem S_rec {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) (r x : Nat) :
    hk K p c (S K p c a (r + 1)) x = K.add (S K p c a (r + 2) x) (K.mul c (S K p c a r x)) := by
  have h := md_unique (n := p) (a := p * x) (q := x) (r := 0) hp (by lib_nat)
  show K.add (S K p c a (r + 1) (p * x)) (cond (Nat.beq (md p x) 0) (K.mul c (S K p c a (r + 1) (dv p x))) K.zero)
    = K.add (K.add (a (x * p ^ (r + 2))) (cond (Nat.beq (md p x) 0) (K.mul c (S K p c a (r + 1) (dv p x))) K.zero))
        (K.mul c (S K p c a r x))
  show K.add (K.add (a (p * x * p ^ (r + 1))) (cond (Nat.beq (md p (p * x)) 0) (K.mul c (S K p c a r (dv p (p * x)))) K.zero))
      (cond (Nat.beq (md p x) 0) (K.mul c (S K p c a (r + 1) (dv p x))) K.zero) = _
  rw [h.1, h.2, show p * x * p ^ (r + 1) = x * p ^ (r + 2) by show p * x * (p ^ r * p) = x * (p ^ r * p * p); lib_nat]
  show K.add (K.add (a (x * p ^ (r + 2))) (K.mul c (S K p c a r x))) _ = _
  generalize a (x * p ^ (r + 2)) = A
  generalize K.mul c (S K p c a r x) = B
  generalize cond (Nat.beq (md p x) 0) (K.mul c (S K p c a (r + 1) (dv p x))) K.zero = C
  lib_ring

theorem S_hkr2 {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) :
    ∀ r, (∀ x, S K p c a r x = hkr K p c r a x) ∧ (∀ x, S K p c a (r + 1) x = hkr K p c (r + 1) a x)
  | 0 => ⟨fun _ => rfl, fun x => S_one K p c a x⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := S_hkr2 hp c a r
    refine ⟨ih1, fun x => ?_⟩
    show S K p c a (r + 2) x = K.add (hk K p c (hkr K p c (r + 1) a) x) (K.neg (K.mul c (hkr K p c r a x)))
    rw [← hk_ext K p c _ _ ih1 x, S_rec K hp c a r x, ih0 x]
    generalize S K p c a (r + 2) x = A
    generalize hkr K p c r a x = B
    lib_ring

theorem S_hkr {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) (r x : Nat) : S K p c a r x = hkr K p c r a x :=
  (S_hkr2 K hp c a r).1 x

end LibHeckePowS

#print axioms LibHeckePowS.S_one
#print axioms LibHeckePowS.S_rec
#print axioms LibHeckePowS.S_hkr2
#print axioms LibHeckePowS.S_hkr
