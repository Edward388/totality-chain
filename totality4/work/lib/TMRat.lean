/-
  lib/TMRat.lean — T46 shared library, cycle 103: Taylor models with rational coefficients (ℚ version).

    absQ x                   |x| = |num| / den (kept in lowest terms)
    ratAbs : LibTM.Abs ratR ratPos
    ev_bound_rat, rep_mul_rat, rep_trunc_rat, rep_bracket_rat     ℚ versions of LibTM·LibTMB (htot = rat_total)
  (agent3 plan (2) "over the abstract ordered field" done directly over ℚ; numerics decided via LibFastRat/LibRatCmp.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RatCmp
import lib.TMBound

namespace LibTMRat
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibInt LibTM

def absQ (x : Q) : Q := ⟨Int.ofNat (absN x.num), x.den, x.den_pos, x.red⟩

/-- Numerator of |x| ± x ≥ 0. -/
theorem abs_pm (n : Int) : (∃ k, Int.ofNat (absN n) + -n = Int.ofNat k) ∧ (∃ k, Int.ofNat (absN n) + n = Int.ofNat k) := by
  cases n with
  | ofNat a => exact ⟨⟨0, by show Int.ofNat a + -Int.ofNat a = Int.ofNat 0; lib_int⟩, ⟨a + a, by show Int.ofNat a + Int.ofNat a = Int.ofNat (a + a); lib_int⟩⟩
  | negSucc a =>
    refine ⟨⟨(a + 1) + (a + 1), ?_⟩, ⟨0, ?_⟩⟩
    · show Int.ofNat (a + 1) + -Int.negSucc a = Int.ofNat ((a + 1) + (a + 1))
      rw [show Int.negSucc a = -Int.ofNat (a + 1) from rfl]; lib_int
    · show Int.ofNat (a + 1) + Int.negSucc a = Int.ofNat 0
      rw [show Int.negSucc a = -Int.ofNat (a + 1) from rfl]; lib_int

def ratAbs : Abs ratR ratPos where
  ab := absQ
  nn_ab x := ⟨_, rfl⟩
  close_ab x := by
    apply fold_close ratR ratPos
    · show NN (addQ (absQ x) (negQ x))
      rw [show absQ x = normQ (Int.ofNat (absN x.num)) x.den x.den_pos from self_norm (absQ x)]
      conv => arg 1; arg 2; rw [self_norm x]
      rw [neg_n, add_nn]
      obtain ⟨k, hk⟩ := (abs_pm x.num).1
      exact nn_normQ _ ⟨k * x.den, by
        rw [show Int.ofNat (absN x.num) * Int.ofNat x.den + -x.num * Int.ofNat x.den
          = (Int.ofNat (absN x.num) + -x.num) * Int.ofNat x.den by lib_int, hk]; rfl⟩
    · show NN (addQ (absQ x) x)
      rw [show absQ x = normQ (Int.ofNat (absN x.num)) x.den x.den_pos from self_norm (absQ x)]
      conv => arg 1; arg 2; rw [self_norm x]
      rw [add_nn]
      obtain ⟨k, hk⟩ := (abs_pm x.num).2
      exact nn_normQ _ ⟨k * x.den, by
        rw [show Int.ofNat (absN x.num) * Int.ofNat x.den + x.num * Int.ofNat x.den
          = (Int.ofNat (absN x.num) + x.num) * Int.ofNat x.den by lib_int, hk]; rfl⟩

theorem ev_bound_rat {w s : Q} (hw : ratPos.nn w) (hs : Close ratR ratPos w s ratR.zero) (p : List Q) :
    Close ratR ratPos (nb ratR ratPos ratAbs p w) (LibPoly.ev ratR p s) ratR.zero :=
  ev_bound ratR ratPos rat_total ratAbs hw hs p

theorem rep_mul_rat {f g : Q → Q} {p q : List Q} {r r' w : Q} (hw : ratPos.nn w) (hr' : ratPos.nn r')
    (hf : Rep ratR ratPos f p r w) (hg : Rep ratR ratPos g q r' w) :
    Rep ratR ratPos (fun s => ratR.mul (f s) (g s)) (LibPoly.mulP ratR p q)
      (ratR.add (ratR.add (ratR.mul r (nb ratR ratPos ratAbs q w)) (ratR.mul r r')) (ratR.mul (nb ratR ratPos ratAbs p w) r')) w :=
  rep_mul ratR ratPos rat_total ratAbs hw hr' hf hg

theorem rep_trunc_rat {f : Q → Q} {p : List Q} {r w : Q} (hw : ratPos.nn w) (n : Nat) (hf : Rep ratR ratPos f p r w) :
    Rep ratR ratPos f (tk n p).1 (ratR.add r (ratR.mul (LibRing.pw ratR w n) (nb ratR ratPos ratAbs (tk n p).2 w))) w :=
  rep_trunc ratR ratPos rat_total ratAbs hw n hf

theorem rep_bracket_rat {f : Q → Q} {c : Q} {p : List Q} {r w s : Q} (hw : ratPos.nn w)
    (hf : Rep ratR ratPos f (c :: p) r w) (hs : Close ratR ratPos w s ratR.zero) :
    le ratR ratPos (ratR.add c (ratR.neg (ratR.add (ratR.mul w (nb ratR ratPos ratAbs p w)) r))) (f s) ∧
    le ratR ratPos (f s) (ratR.add c (ratR.add (ratR.mul w (nb ratR ratPos ratAbs p w)) r)) :=
  LibTMB.rep_bracket ratR ratPos rat_total ratAbs hw hf hs

end LibTMRat

#print axioms LibTMRat.ratAbs
#print axioms LibTMRat.ev_bound_rat
#print axioms LibTMRat.rep_bracket_rat

#print axioms LibTMRat.abs_pm
#print axioms LibTMRat.rep_mul_rat
#print axioms LibTMRat.rep_trunc_rat
