/-
  lang/OrbDetCnt — LGL Shimura step E11: summing the orbital count over the trace gives the order of SL_2(F_p).
  For every prime p = 2 m + 3:
      Σ_x G(x^2) = Σ_y (1 + χ(y)) G(y)                       (sq_push, from lang/SqCount.sq_count)
      Σ_x χ(x^2 − c) = −1 for c ≠ 0                           (chi_shift: Σ χ(y − c) = 0 and Σ χ(y (y − c)) = −1)
      Σ_t #{M : tr M = t, det M = d} = p^3 − p for d ≠ 0       (det_count, with lang/OrbCountGen and 4 d ≠ 0)
  so #{M ∈ M_2(F_p) : det M = d} = p^3 − p = |SL_2(F_p)| for every d ≠ 0.
    sq_push, neg_ne, chi_shift, four_d_ne, det_count
  Lean 4 core plus lang/OrbCountSum; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbCountSum

namespace OrbDetCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **Σ_x G(x^2) = Σ_y (1 + χ(y)) G(y).** -/
theorem sq_push (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (G : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun x => G ((ring (2 * m + 1 + 1)).mul x x)) (L m) = sumK LibInt.intR (fun y => (1 + chi m y) * G y) (L m) := by
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have e1 : sumK LibInt.intR (fun x => G ((ring (2 * m + 1 + 1)).mul x x)) (L m)
      = sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => LibInt.intR.mul (delta LibInt.intR y ((ring (2 * m + 1 + 1)).mul x x)) (G y)) (L m)) (L m) :=
    sumK_ext LibInt.intR _ _ (fun x => (pick LibInt.intR (L m) hc G ((ring (2 * m + 1 + 1)).mul x x)).symm) (L m)
  rw [e1, sumK_swap]
  refine sumK_ext LibInt.intR _ _ (fun y => ?_) (L m)
  have e2 : sumK LibInt.intR (fun x => LibInt.intR.mul (delta LibInt.intR y ((ring (2 * m + 1 + 1)).mul x x)) (G y)) (L m)
      = sumK LibInt.intR (fun x => LibInt.intR.mul (G y) (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) y)) (L m) :=
    sumK_ext LibInt.intR _ _ (fun x => by rw [delta_symm LibInt.intR y, LibInt.intR.mul_comm]) (L m)
  rw [e2, ← mul_sumK LibInt.intR (G y) (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) y) (L m), SqCount.sq_count m hpr y]
  show G y * (1 + chi m y) = (1 + chi m y) * G y
  lib_int

theorem neg_ne (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).neg c ≠ (ring (2 * m + 1 + 1)).zero := fun h => hc (by
  have e : c = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg c) := by lib_ring
  rw [e, h]
  lib_ring)

/-- **Σ_x χ(x^2 − c) = −1 for c ≠ 0.** -/
theorem chi_shift (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg c))) (L m) = -1 := by
  rw [sq_push m hpr (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)))]
  have e : ∀ y : Zp (2 * m + 1 + 1), (1 + chi m y) * chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c))
      = chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)) + chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c))) := fun y => by
    rw [chi_mul m hpr]
    lib_int
  rw [sumK_ext LibInt.intR _ _ e (L m)]
  have hs := sumK_add LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)))
    (fun y => chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)))) (L m)
  have h0 : sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c))) (L m) = 0 :=
    (shift_sum m (chi m) ((ring (2 * m + 1 + 1)).neg c)).trans (chi_sum m hpr)
  have h1 := sum_xxd m hpr ((ring (2 * m + 1 + 1)).neg c) (neg_ne m c hc)
  have e2 : sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)) + chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)))) (L m)
      = sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c))) (L m)
        + sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg c)))) (L m) := hs
  rw [e2, h0, h1]
  rfl

theorem four_d_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d : Zp (2 * m + 1 + 1)) (hd : d ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d ≠ (ring (2 * m + 1 + 1)).zero := fun h => hd (by
  have e : d = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d) := by
    have e0 : d = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) d := by
      rw [OrbCountSum.four_inv m hpr]
      lib_ring
    exact e0.trans (by lib_ring)
  rw [e, h]
  lib_ring)

/-- **#{M : det M = d} = Σ_t #{M : tr M = t, det M = d} = p^3 − p for d ≠ 0.** -/
theorem det_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d : Zp (2 * m + 1 + 1)) (hd : d ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun t => OrbCountGen.mcount m t d) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
  rw [sumK_ext LibInt.intR _ _ (fun t => OrbCountGen.count_formula m hpr t d) (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun t => ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)
  have hm := (mul_sumK LibInt.intR (((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun t => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)).symm
  have e2 : sumK LibInt.intR (fun t => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * sumK LibInt.intR (fun t => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m) :=
    hs.trans (congrArg (fun x => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + x) hm)
  rw [e2, OrbCountGen.sum_const m, chi_shift m hpr ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d) (four_d_ne m hpr d hd)]
  lib_int

end OrbDetCnt

#print axioms OrbDetCnt.sq_push
#print axioms OrbDetCnt.neg_ne
#print axioms OrbDetCnt.chi_shift
#print axioms OrbDetCnt.four_d_ne
#print axioms OrbDetCnt.det_count
