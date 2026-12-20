/-
  lib/acc/AccFqData.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): the field hypotheses of
  the short-seed theorems from finite-field data. For F : FFData R (LibKumTower) every element satisfies
  a^(|F| ) = a with |F| = usz F + 1 = |els| (fq_fix, fq_len), so when |F| = p^(e+1) the hypothesis hF of
  AccMajShort / AccSymShort holds (fq_hF); the other hypotheses are fields of F (nozd, one_ne, hch, hp, dist).
  With AccFq.fq_tower this supplies GF(p^(p^kk)) for every kk.
    fq_fix          pw a (usz F + 1) = a
    fq_len          |els| = usz F + 1
    fq_hF           usz F + 1 = (p1 + 1)^(e + 1)  ⇒  ∀ a, pw a ((p1 + 1)^(e + 1)) = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymShort
import lib.MuEll

namespace LibAccFqData
open DetChain LibRing LibKumTower LibKumTowerList LibMuEll

theorem fq_fix {R : Type} (F : FFData R) (a : R) : pw F.K a (usz F + 1) = a := by
  cases F.dec a F.K.zero with
  | isTrue h =>
    rw [h]
    show F.K.mul (pw F.K F.K.zero (usz F)) F.K.zero = F.K.zero
    generalize pw F.K F.K.zero (usz F) = u; lib_ring
  | isFalse h =>
    show F.K.mul (pw F.K a (usz F)) a = a
    rw [fer_FD F a h]; lib_ring

theorem fq_len {R : Type} (F : FFData R) : F.els.length = usz F + 1 := (len_units F).symm

theorem fq_hF {R : Type} (F : FFData R) (e : Nat) (hD : usz F + 1 = (F.p1 + 1) ^ (e + 1)) :
    ∀ a : R, pw F.K a ((F.p1 + 1) ^ (e + 1)) = a := fun a => by
  rw [← hD]; exact fq_fix F a

end LibAccFqData

#print axioms LibAccFqData.fq_fix
#print axioms LibAccFqData.fq_len
#print axioms LibAccFqData.fq_hF
