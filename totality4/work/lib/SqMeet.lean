/-
  lib/SqMeet.lean — T46 shared library: the pigeonhole step behind lib/QuadNormSurj, in general form.
  R = F_p (every element fixed by the Frobenius, no zero divisors, 1 ≠ 0), p = k + 1 = 2m + 1:
    meet       fA, fB injective on castN 0, …, castN m ⇒ ∃ i j ≤ m, fA (castN i) = fB (castN j)
    sq_shift   for every c, x ↦ c − x² and x ↦ c + x² are injective on castN 0, …, castN m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadNormSurj

namespace LibSqMeet
open DetChain LibRing LibPoly LibSqList

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem meet (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m) (hall : ∀ x : R, pw K x (k + 1) = x)
    (fA fB : R → R) (hA : ∀ i j, i < j → j ≤ m → fA (castN K i) ≠ fA (castN K j))
    (hB : ∀ i j, i < j → j ≤ m → fB (castN K i) ≠ fB (castN K j)) :
    ∃ i j, i ≤ m ∧ j ≤ m ∧ fA (castN K i) = fB (castN K j) :=
  match cross (lstF K fA m) (lstF K fB m) with
  | Or.inl ⟨y, hyB, hyA⟩ =>
    match mem_lstF K fB y m hyB, mem_lstF K fA y m hyA with
    | ⟨j, hj, ej⟩, ⟨i, hi, ei⟩ => ⟨i, j, hi, hj, ei.symm.trans ej⟩
  | Or.inr hdis => by
    exfalso
    have hd := LibPairList.dist_app _ _ (dist_lstF K fA m hA m (Nat.le_refl m)) (dist_lstF K fB m hB m (Nat.le_refl m))
      (fun a ha b hb => hdis b hb a ha)
    have hsub := LibDist.sub_len _ (LibCastNChar.fpl K (k + 1)) hd (fun x _ =>
      match LibPtFpFix.fix_prime K k hp hc hK h10 x (hall x) with
      | ⟨i, hi, e⟩ => by rw [e]; exact LibCastNChar.castN_mem_fpl K (k + 1) i hi)
    rw [LibPairList.len_app, len_lstF, len_lstF, LibCastNChar.len_fpl, hk,
      show m + 1 + (m + 1) = 2 * m + 1 + 1 by lib_nat] at hsub
    exact Nat.not_succ_le_self _ hsub

omit [DecidableEq R] in
include hp hc in
theorem sq_shift (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m) (c : R) (s : R) (hs : s = K.one ∨ s = K.neg K.one)
    (i j : Nat) (hij : i < j) (hj : j ≤ m) :
    K.add c (K.mul s (K.mul (castN K i) (castN K i))) ≠ K.add c (K.mul s (K.mul (castN K j) (castN K j))) := by
  intro e
  apply sq_inj K k hp hc hK h10 m hk i j hij hj
  have e2 : K.mul s (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) = K.zero := by
    calc K.mul s (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j))))
        = K.add (K.add c (K.mul s (K.mul (castN K i) (castN K i)))) (K.neg (K.add c (K.mul s (K.mul (castN K j) (castN K j))))) := by
          generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
      _ = K.zero := by rw [e]; generalize K.add c (K.mul s (K.mul (castN K j) (castN K j))) = u; lib_ring
  have hs0 : s ≠ K.zero := by
    cases hs with
    | inl h => rw [h]; exact h10
    | inr h => rw [h]; intro h'; apply h10
               calc K.one = K.neg (K.neg K.one) := by lib_ring
                 _ = K.zero := by rw [h']; lib_ring
  cases hK _ _ e2 with
  | inl h => exact absurd h hs0
  | inr h =>
    calc K.mul (castN K i) (castN K i)
        = K.add (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) (K.mul (castN K j) (castN K j)) := by
          generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
      _ = K.mul (castN K j) (castN K j) := by rw [h]; generalize K.mul (castN K j) (castN K j) = v; lib_ring

end LibSqMeet

#print axioms LibSqMeet.meet
#print axioms LibSqMeet.sq_shift
