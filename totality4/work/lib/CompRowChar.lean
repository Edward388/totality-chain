/-
  lib/CompRowChar.lean — T46 shared library: characteristic polynomial and norm of the row-form companion
  matrix of lib/DetCompanion (rows e_(j+1), last row −a), by transposing to lib/CompanionChar.xc.
    idM_cond        idM p q = [q = p] as a Nat.beq condition
    chR             x I − comp (n + 1) a
    char_row        det(x I − comp) = x^(n+1) + Σ_(i ≤ n) a_i x^i
    det_comp_row    det(−comp) = a_0  (x = 0), i.e. det comp = (−1)^(n+1) a_0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetCompanion
import lib.CompanionChar
import lib.NormChar
import lib.DetTrans
import lib.DetScale

namespace LibCompRowChar
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDetCompanion LibCompanionChar LibDetTrans

variable {R : Type} (K : CRing R)

theorem idM_cond (p q : Nat) : idM K p q = cond (Nat.beq q p) K.one K.zero := by
  cases h : Nat.beq q p with
  | true =>
    have e : q = p := Nat.eq_of_beq_eq_true h
    subst e
    exact LibNormChar.idM_eq K q
  | false =>
    have e : q ≠ p := Nat.ne_of_beq_eq_false h
    exact LibNormChar.idM_ne K (fun e' => e e'.symm)

/-- x I − comp (n + 1) a. -/
def chR (n : Nat) (a : Nat → R) (x : R) : Nat → Nat → R := fun j k =>
  K.add (K.mul x (idM K j k)) (K.neg (comp K (n + 1) a j k))

/-- **det(x I − C) = x^(n+1) + Σ_(i ≤ n) a_i x^i** for the row-form companion matrix. -/
theorem char_row (n : Nat) (a : Nat → R) (x : R) :
    det K (n + 1) (chR K n a x) = K.add (pw K x (n + 1)) (sum (toSemi K) (fun i => K.mul (a i) (pw K x i)) (rng (n + 1))) := by
  rw [← det_trans K (n + 1) (chR K n a x), ← char_comp K n a x]
  refine det_ext K (n + 1) _ _ (fun i j hi hj => ?_)
  show K.add (K.mul x (idM K j i)) (K.neg (cond (Nat.beq j n) (K.neg (a i)) (idM K (j + 1) i)))
    = K.add (K.add (cond (Nat.beq j n) (a i) K.zero) (cond (Nat.beq i j) x K.zero)) (K.neg (cond (Nat.beq i (j + 1)) K.one K.zero))
  rw [idM_cond K j i, idM_cond K (j + 1) i]
  cases h1 : Nat.beq j n with
  | true =>
    have ejn : j = n := Nat.eq_of_beq_eq_true h1
    cases h3 : Nat.beq i (j + 1) with
    | true =>
      have e : i = j + 1 := Nat.eq_of_beq_eq_true h3
      rw [e, ejn] at hi
      exact absurd hi (Nat.lt_irrefl _)
    | false =>
      cases h2 : Nat.beq i j with
      | true => show K.add (K.mul x K.one) (K.neg (K.neg (a i))) = K.add (K.add (a i) x) (K.neg K.zero); lib_ring
      | false => show K.add (K.mul x K.zero) (K.neg (K.neg (a i))) = K.add (K.add (a i) K.zero) (K.neg K.zero); lib_ring
  | false =>
    cases h2 : Nat.beq i j with
    | true =>
      cases h3 : Nat.beq i (j + 1) with
      | true =>
        have e2 : i = j := Nat.eq_of_beq_eq_true h2
        have e3 : i = j + 1 := Nat.eq_of_beq_eq_true h3
        exact absurd (e2.symm.trans e3) (Nat.ne_of_lt (Nat.lt_succ_self j))
      | false => show K.add (K.mul x K.one) (K.neg K.zero) = K.add (K.add K.zero x) (K.neg K.zero); lib_ring
    | false =>
      cases h3 : Nat.beq i (j + 1) with
      | true => show K.add (K.mul x K.zero) (K.neg K.one) = K.add (K.add K.zero K.zero) (K.neg K.one); lib_ring
      | false => show K.add (K.mul x K.zero) (K.neg K.zero) = K.add (K.add K.zero K.zero) (K.neg K.zero); lib_ring

/-- **det(−C) = a_0** (the constant term; x = 0 in char_row). -/
theorem det_comp_row (n : Nat) (a : Nat → R) :
    det K (n + 1) (chR K n a K.zero) = a 0 := by
  rw [char_row, show n + 1 = 1 + n by lib_nat, sum_rng_add, LibBinom.sum_rng_one]
  have hz : sum (toSemi K) (fun i => K.mul (a (1 + i)) (pw K K.zero (1 + i))) (rng n) = K.zero :=
    (sum_ext (toSemi K) _ (fun _ => K.zero) (fun i => by
      rw [show 1 + i = i + 1 by lib_nat]; show K.mul (a (i + 1)) (K.mul (pw K K.zero i) K.zero) = K.zero; lib_ring) _).trans
      (sum_zero (toSemi K) _)
  rw [hz, show 1 + n = n + 1 by lib_nat]
  show K.add (K.mul (pw K K.zero n) K.zero) (K.add (K.mul (a 0) K.one) K.zero) = a 0
  lib_ring

/-- **det C = (−1)^(n+1) a_0.** -/
theorem det_comp (n : Nat) (a : Nat → R) : det K (n + 1) (comp K (n + 1) a) = K.mul (sg K (n + 1)) (a 0) := by
  have e : det K (n + 1) (chR K n a K.zero) = det K (n + 1) (fun i j => K.mul (K.neg K.one) (comp K (n + 1) a i j)) :=
    det_ext K (n + 1) _ _ (fun i j _ _ => by
      show K.add (K.mul K.zero (idM K i j)) (K.neg (comp K (n + 1) a i j)) = K.mul (K.neg K.one) (comp K (n + 1) a i j)
      lib_ring)
  rw [LibDetScale.det_smul, det_comp_row] at e
  have hs := sg_sq K (n + 1)
  calc det K (n + 1) (comp K (n + 1) a)
      = K.mul (K.mul (sg K (n + 1)) (sg K (n + 1))) (det K (n + 1) (comp K (n + 1) a)) := by rw [hs]; lib_ring
    _ = K.mul (sg K (n + 1)) (K.mul (pw K (K.neg K.one) (n + 1)) (det K (n + 1) (comp K (n + 1) a))) := by
        show _ = K.mul (sg K (n + 1)) (K.mul (sg K (n + 1)) _); lib_ring
    _ = _ := by rw [← e]

end LibCompRowChar

#print axioms LibCompRowChar.idM_cond
#print axioms LibCompRowChar.char_row
#print axioms LibCompRowChar.det_comp_row
#print axioms LibCompRowChar.det_comp
