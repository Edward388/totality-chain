/-
  lib/PolWRec.lean — T46 shared library: the entries of window 1's Witt recursion list satisfy the ghost equations
  (fifth step of the open step L-WITTPOLY; lib/PolWDiv). In any commutative ring, if every division step up to N is
  exact (a Bool test, checked by computation for given p, N), then for q_i = evalW (Q_i),
      evalW (num m) = w_m(q)   for every m ≤ N.
    numRest                     the numerator of the step n + 1 (the fold inside wittList)
    wittList_stable             Q_i does not change once computed
    eval_numRest                evalW (numRest n) = evalW (num (n+1)) − Σ_(i≤n) p^i q_i^(p^(n+1−i))
    rec_ghost                   the ghost equations
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWDiv

namespace LibPolWRec
open DetChain LibRing LibSum LibZp LibCastZ LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv

/-- the numerator of the step n + 1 of wittList. -/
def numRest (p : Nat) (num : Nat → PolW) (n : Nat) : PolW :=
  (List.range (n + 1)).foldl (fun acc i =>
    addW acc (scW (-(Int.ofNat (p ^ i))) (powW (nthW (wittList p num n) i) (p ^ (n + 1 - i))))) (num (n + 1))

theorem wittList_stable (p : Nat) (num : Nat → PolW) (n i : Nat) (h : i ≤ n) :
    ∀ d, nthW (wittList p num (n + d)) i = nthW (wittList p num n) i
  | 0 => rfl
  | d + 1 => (nthW_wittList_lt p num (n + d) i (Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_add_right n d)))).trans
      (wittList_stable p num n i h d)

theorem wittList_stable' (p : Nat) (num : Nat → PolW) (n N i : Nat) (h : i ≤ n) (hN : n ≤ N) :
    nthW (wittList p num N) i = nthW (wittList p num n) i := by
  match Nat.le.dest hN with
  | ⟨d, hd⟩ => rw [← hd]; exact wittList_stable p num n i h d

section
variable {R : Type} (K : CRing R)

theorem sum_add' (f g : Nat → R) : ∀ l : List Nat,
    sum (toSemi K) (fun i => K.add (f i) (g i)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | i :: l => by
    show K.add (K.add (f i) (g i)) (sum (toSemi K) _ l) = K.add (K.add (f i) (sum (toSemi K) f l)) (K.add (g i) (sum (toSemi K) g l))
    rw [sum_add' f g l]
    generalize f i = a; generalize g i = b; generalize sum (toSemi K) f l = c; generalize sum (toSemi K) g l = d; lib_ring

theorem sum_zero' (f : Nat → R) : ∀ l : List Nat, (∀ i, f i = K.zero) → sum (toSemi K) f l = K.zero
  | [], _ => rfl
  | i :: l, h => by
    show K.add (f i) (sum (toSemi K) f l) = K.zero
    rw [h i, sum_zero' f l h]; lib_ring

theorem intK_negpow (p i : Nat) : intK K (-(Int.ofNat (p ^ i))) = K.neg (pw K (castN K p) i) := by
  rw [intK_castZ, castZ_neg, ← intK_castZ]
  show K.neg (natK K (p ^ i)) = _
  rw [natK_castN, LibZpRing.castN_pow]

/-- **The numerator of step n + 1.** -/
theorem eval_numRest (k : Nat) (num : Nat → PolW) (x : Nat → R) (n : Nat) :
    K.add (evalW K x (numRest (k + 2) num n))
      (sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i)
        (pw K (evalW K x (nthW (wittList (k + 2) num n) i)) ((k + 2) ^ (n + 1 - i)))) (rng (n + 1))) =
      evalW K x (num (n + 1)) := by
  show K.add (evalW K x ((List.range (n + 1)).foldl _ (num (n + 1)))) _ = _
  rw [eval_foldl_add, range_rng]
  generalize hA : sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i)
        (pw K (evalW K x (nthW (wittList (k + 2) num n) i)) ((k + 2) ^ (n + 1 - i)))) (rng (n + 1)) = A
  generalize hB : sum (toSemi K) (fun i => evalW K x (scW (-(Int.ofNat ((k + 2) ^ i)))
    (powW (nthW (wittList (k + 2) num n) i) ((k + 2) ^ (n + 1 - i))))) (rng (n + 1)) = B
  have hAB : K.add B A = K.zero := by
    rw [← hA, ← hB, ← sum_add']
    refine sum_zero' K _ _ (fun i => ?_)
    show K.add (evalW K x (scW _ _)) _ = K.zero
    rw [eval_scW, eval_powW, powK_pw, intK_negpow]
    generalize pw K (castN K (k + 2)) i = a
    generalize pw K (evalW K x (nthW (wittList (k + 2) num n) i)) ((k + 2) ^ (n + 1 - i)) = b; lib_ring
  revert hAB; generalize evalW K x (num (n + 1)) = c; intro hAB
  rw [show K.add (K.add c B) A = K.add c (K.add B A) by lib_ring, hAB]; lib_ring

/-- **The ghost equations of the recursion list.** -/
theorem rec_ghost (k : Nat) (num : Nat → PolW) (x : Nat → R) (N : Nat)
    (hok : ∀ j, j < N → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) num j) = true) :
    ∀ m, m ≤ N → evalW K x (num m) = LibGhostInt.ghost K k (fun i => evalW K x (nthW (wittList (k + 2) num N) i)) m
  | 0, _ => by
    show _ = K.add (K.mul K.one (K.mul K.one (evalW K x (nthW (wittList (k + 2) num N) 0)))) K.zero
    rw [wittList_stable' (k + 2) num 0 N 0 (Nat.le_refl 0) (Nat.zero_le N)]
    rw [nthW_wittList_zero]
    generalize evalW K x (num 0) = u; lib_ring
  | m + 1, hm => by
    let q : Nat → R := fun i => evalW K x (nthW (wittList (k + 2) num N) i)
    have hq : ∀ i, i < m + 1 → q i = evalW K x (nthW (wittList (k + 2) num m) i) := fun i hi =>
      congrArg (evalW K x) (wittList_stable' (k + 2) num m N i (Nat.le_of_lt_succ hi) (Nat.le_of_succ_le hm))
    have htop : q (m + 1) = evalW K x (divW (Int.ofNat ((k + 2) ^ (m + 1))) (numRest (k + 2) num m)) := by
      show evalW K x (nthW (wittList (k + 2) num N) (m + 1)) = _
      rw [wittList_stable' (k + 2) num (m + 1) N (m + 1) (Nat.le_refl _) hm, nthW_wittList_top]; rfl
    have hdiv := eval_divW K x _ _ (hok m hm)
    rw [← htop] at hdiv
    show _ = sum (toSemi K) _ (rng (m + 1 + 1))
    rw [LibSum.sum_rng_succ]
    rw [← eval_numRest K k num x m, ← hdiv]
    have hs : sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (q i) (Nat.pow (k + 2) (m + 1 - i)))) (rng (m + 1)) =
        sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i)
          (pw K (evalW K x (nthW (wittList (k + 2) num m) i)) ((k + 2) ^ (m + 1 - i)))) (rng (m + 1)) :=
      LibGhostInt.sum_rng_ext K _ _ (m + 1) (fun i hi => by rw [hq i hi]; rfl)
    show _ = K.add (sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (q i) (Nat.pow (k + 2) (m + 1 - i)))) (rng (m + 1)))
      (K.mul (pw K (castN K (k + 2)) (m + 1)) (pw K (q (m + 1)) (Nat.pow (k + 2) (m + 1 - (m + 1)))))
    rw [hs, Nat.sub_self]
    show _ = K.add _ (K.mul _ (K.mul K.one (q (m + 1))))
    rw [intK_castZ]
    show K.add (K.mul (q (m + 1)) (castN K ((k + 2) ^ (m + 1)))) _ = _
    rw [LibZpRing.castN_pow]
    generalize q (m + 1) = a; generalize pw K (castN K (k + 2)) (m + 1) = b
    generalize sum (toSemi K) _ (rng (m + 1)) = c; lib_ring

end
end LibPolWRec

#print axioms LibPolWRec.numRest
#print axioms LibPolWRec.wittList_stable
#print axioms LibPolWRec.wittList_stable'
#print axioms LibPolWRec.sum_add'
#print axioms LibPolWRec.sum_zero'
#print axioms LibPolWRec.intK_negpow
#print axioms LibPolWRec.eval_numRest
#print axioms LibPolWRec.rec_ghost
