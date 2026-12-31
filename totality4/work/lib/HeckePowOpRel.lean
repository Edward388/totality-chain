/-
  lib/HeckePowOpRel.lean — T46 shared library (G1456, agent1 T51): the Hecke relation for the operators T_{p^r}.

    hk_hkr        T_p T_{p^r} = T_{p^r} T_p
    op_step       T_{p^(d+s+1)} T_{p^(s+1)} − c·T_{p^(d+s)} T_{p^s} = T_{p^(d+2s+2)}
    hso d s       Σ_{i=0}^{s} c^i·T_{p^(d+2(s−i))}  (recursively)
    op_mul_rel    T_{p^(d+s)} T_{p^s} = Σ_{i=0}^{s} c^i·T_{p^(d+2s−2i)}   (pointwise on every sequence)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowComm

namespace LibHeckePowOpRel
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibHeckePowOp LibHeckePowComm

variable {R : Type} (K : CRing R)

theorem hk_hkr2 (p : Nat) (c : R) (a : Nat → R) :
    ∀ r, (∀ n, hkr K p c r (hk K p c a) n = hk K p c (hkr K p c r a) n)
      ∧ (∀ n, hkr K p c (r + 1) (hk K p c a) n = hk K p c (hkr K p c (r + 1) a) n)
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hk_hkr2 p c a r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p c (hkr K p c (r + 1) (hk K p c a)) n) (K.neg (K.mul c (hkr K p c r (hk K p c a) n)))
      = hk K p c (fun i => K.add (hk K p c (hkr K p c (r + 1) a) i) (K.neg (K.mul c (hkr K p c r a i)))) n
    rw [hk_comb K p c c, hk_ext K p c _ _ ih1 n, ih0 n]

theorem hk_hkr (p : Nat) (c : R) (a : Nat → R) (r n : Nat) :
    hkr K p c r (hk K p c a) n = hk K p c (hkr K p c r a) n :=
  (hk_hkr2 K p c a r).1 n

theorem hkr_two (p : Nat) (c : R) (a : Nat → R) (r n : Nat) :
    hkr K p c (r + 2) a n = K.add (hk K p c (hkr K p c (r + 1) a) n) (K.neg (K.mul c (hkr K p c r a n))) := rfl

theorem op_step (p : Nat) (c : R) :
    ∀ s d (a : Nat → R) n,
      K.add (hkr K p c (d + s + 1) (hkr K p c (s + 1) a) n) (K.neg (K.mul c (hkr K p c (d + s) (hkr K p c s a) n)))
        = hkr K p c (d + s + s + 2) a n
  | 0, d, a, n => by
    show K.add (hkr K p c (d + 1) (hk K p c a) n) (K.neg (K.mul c (hkr K p c d a n))) = hkr K p c (d + 2) a n
    rw [hk_hkr K p c a (d + 1) n, hkr_two]
  | s + 1, d, a, n => by
    have ih := op_step p c s (d + 2) a n
    rw [show d + 2 + s + s + 2 = d + (s + 1) + (s + 1) + 2 by lib_nat,
      show d + 2 + s + 1 = d + s + 1 + 2 by lib_nat, show d + 2 + s = d + s + 2 by lib_nat,
      hkr_two K p c (hkr K p c (s + 1) a) (d + s + 1) n] at ih
    rw [← ih, show d + (s + 1) + 1 = d + s + 2 from rfl, show d + (s + 1) = d + s + 1 from rfl,
      hkr_ext K p c (hkr K p c (s + 1 + 1) a)
        (fun i => K.add (hk K p c (hkr K p c (s + 1) a) i) (K.neg (K.mul c (hkr K p c s a i)))) (fun _ => rfl),
      hkr_comb K p c c, hk_hkr K p c (hkr K p c (s + 1) a) (d + s + 2) n]
    generalize hk K p c (hkr K p c (d + s + 2) (hkr K p c (s + 1) a)) n = A
    generalize hkr K p c (d + s + 2) (hkr K p c s a) n = B
    generalize hkr K p c (d + s + 1) (hkr K p c (s + 1) a) n = C
    lib_ring

def hso (p : Nat) (c : R) (d : Nat) (a : Nat → R) (n : Nat) : Nat → R
  | 0 => hkr K p c d a n
  | s + 1 => K.add (hkr K p c (d + s + s + 2) a n) (K.mul c (hso p c d a n s))

theorem op_mul_rel (p : Nat) (c : R) (d : Nat) (a : Nat → R) (n : Nat) :
    ∀ s, hkr K p c (d + s) (hkr K p c s a) n = hso K p c d a n s
  | 0 => rfl
  | s + 1 => by
    have e := op_step K p c s d a n
    have ih := op_mul_rel p c d a n s
    show hkr K p c (d + s + 1) (hkr K p c (s + 1) a) n = K.add (hkr K p c (d + s + s + 2) a n) (K.mul c (hso K p c d a n s))
    rw [← e, ← ih]
    generalize hkr K p c (d + s + 1) (hkr K p c (s + 1) a) n = P
    generalize hkr K p c (d + s) (hkr K p c s a) n = Q
    lib_ring

end LibHeckePowOpRel

#print axioms LibHeckePowOpRel.hk_hkr
#print axioms LibHeckePowOpRel.op_step
#print axioms LibHeckePowOpRel.op_mul_rel

#print axioms LibHeckePowOpRel.hk_hkr2
#print axioms LibHeckePowOpRel.hkr_two
