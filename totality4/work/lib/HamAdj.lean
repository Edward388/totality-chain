/-
  lib/HamAdj.lean — T46 shared library: the conjugation action of quaternions on themselves, v ↦ u v ū
  (Hamilton product of lib/HamSplit over any commutative ring; for N(u) = 1 this is the map SU(2) → SO(3)):
    conj_hmul_rev   (u v)‾ = v̄ ū
    act u v         u v ū
    re_act          Re(u v ū) = N(u) Re(v)          (pure quaternions go to pure quaternions)
    hnorm_act       N(u v ū) = N(u)² N(v)
    act_comp        act (u1 u2) v = act u1 (act u2 v)
    act_neg         act (−u) v = act u v
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamSL2

namespace LibHamAdj
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2

variable {R : Type} (K : CRing R)

theorem conj_hmul_rev : ∀ u v : Q4 R, hconj K (hmul K u v) = hmul K (hconj K v) (hconj K u)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [hconj, hmul, hmulG]; lib_ring)

def act (u v : Q4 R) : Q4 R := hmul K (hmul K u v) (hconj K u)

theorem re_act : ∀ u v : Q4 R, (act K u v).a = K.mul (hnorm K u) v.a
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    simp only [act, hconj, hnorm, hmul, hmulG]; lib_ring

theorem hnorm_act (u v : Q4 R) : hnorm K (act K u v) = K.mul (K.mul (hnorm K u) (hnorm K u)) (hnorm K v) := by
  have e : hnorm K (hconj K u) = hnorm K u := by
    cases u with
    | mk a b c d => simp only [hnorm, hconj]; lib_ring
  show hnorm K (hmul K (hmul K u v) (hconj K u)) = _
  rw [hnorm_mul, hnorm_mul, e]
  generalize hnorm K u = p; generalize hnorm K v = q; lib_ring

theorem act_comp (u1 u2 v : Q4 R) : act K (hmul K u1 u2) v = act K u1 (act K u2 v) := by
  show hmul K (hmul K (hmul K u1 u2) v) (hconj K (hmul K u1 u2)) = hmul K (hmul K u1 (hmul K (hmul K u2 v) (hconj K u2))) (hconj K u1)
  rw [conj_hmul_rev, hmul_assoc, hmul_assoc, hmul_assoc, hmul_assoc, hmul_assoc]

def hneg (u : Q4 R) : Q4 R := ⟨K.neg u.a, K.neg u.b, K.neg u.c, K.neg u.d⟩

theorem act_neg : ∀ u v : Q4 R, act K (hneg K u) v = act K u v
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [act, hneg, hconj, hmul, hmulG]; lib_ring)

end LibHamAdj

#print axioms LibHamAdj.conj_hmul_rev
#print axioms LibHamAdj.re_act
#print axioms LibHamAdj.hnorm_act
#print axioms LibHamAdj.act_comp
#print axioms LibHamAdj.act_neg
