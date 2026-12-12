/-
  lib/PrismSum.lean — T46 shared library: the double-sum identity behind the prism homotopy (agent1 SC S4;
  used by lib/Prism). For a, b : ℕ → ℕ → R and m : ℕ → R with
      a (i'+1) j = b j i'      (j ≤ i' < n)           (deleting a vertex before the switch)
      a i (i+k+2) = b (i+k+1) i  (i + k + 1 < n + 1)  (deleting a vertex after the switch)
      a i i = m i,  a i (i+1) = m (i+1)  (i < n + 1)   (deleting at the switch)
  the signed sums satisfy
      Σ_(i<n+1) Σ_(j<n+2) (−1)^(i+j) a i j + Σ_(j<n+1) Σ_(i<n) (−1)^(j+i) b j i = m 0 − m (n+1).
    prism_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCobCob
import lib.CapCohom

namespace LibPrismSum
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCobCob

variable {R : Type} (K : CRing R)

def sA (a : Nat → Nat → R) (i j : Nat) : R := K.mul (K.mul (sg K i) (sg K j)) (a i j)

def SA (a : Nat → Nat → R) (n : Nat) : R :=
  sum (toSemi K) (fun i => sum (toSemi K) (fun j => sA K a i j) (rng (n + 2))) (rng (n + 1))

def SB (b : Nat → Nat → R) (n : Nat) : R :=
  sum (toSemi K) (fun j => sum (toSemi K) (fun i => sA K b j i) (rng n)) (rng (n + 1))

theorem sum_cancel (f g : Nat → R) (N : Nat) (h : ∀ i, i < N → f i = K.neg (g i)) :
    K.add (sum (toSemi K) f (rng N)) (sum (toSemi K) g (rng N)) = K.zero := by
  rw [sum_ext_lt K f (fun i => K.neg (g i)) N h, sum_neg]; lib_ring

theorem prism_sum (a b : Nat → Nat → R) (m : Nat → R) :
    ∀ n, (∀ i, i < n + 1 → a i i = m i) → (∀ i, i < n + 1 → a i (i + 1) = m (i + 1)) →
      (∀ j i', j ≤ i' → i' < n → a (i' + 1) j = b j i') →
      (∀ i k, i + k + 1 < n + 1 → a i (i + k + 2) = b (i + k + 1) i) →
      K.add (SA K a n) (SB K b n) = sub K (m 0) (m (n + 1))
  | 0, h3, h4, _, _ => by
    show K.add (K.add (K.add (sA K a 0 0) (K.add (sA K a 0 1) K.zero)) K.zero) (K.add K.zero K.zero) = sub K (m 0) (m 1)
    unfold sA
    rw [h3 0 (Nat.lt_succ_self 0), h4 0 (Nat.lt_succ_self 0)]
    show K.add (K.add (K.add (K.mul (K.mul K.one K.one) (m 0)) (K.add (K.mul (K.mul K.one (K.neg K.one)) (m 1)) K.zero))
      K.zero) (K.add K.zero K.zero) = sub K (m 0) (m 1)
    unfold sub; lib_ring
  | n + 1, h3, h4, h1, h2 => by
    have ih := prism_sum a b m n (fun i hi => h3 i (Nat.lt_succ_of_lt hi)) (fun i hi => h4 i (Nat.lt_succ_of_lt hi))
      (fun j i' hj hi => h1 j i' hj (Nat.lt_succ_of_lt hi))
      (fun i k hk => h2 i k (Nat.lt_succ_of_lt hk))
    -- the A part
    have eA1 : SA K a (n + 1) = K.add (sum (toSemi K) (fun i => sum (toSemi K) (fun j => sA K a i j) (rng (n + 1 + 2))) (rng (n + 1)))
        (sum (toSemi K) (fun j => sA K a (n + 1) j) (rng (n + 1 + 2))) :=
      sum_rng_succ (toSemi K) _ (n + 1)
    have eA2 : sum (toSemi K) (fun i => sum (toSemi K) (fun j => sA K a i j) (rng (n + 1 + 2))) (rng (n + 1))
        = K.add (SA K a n) (sum (toSemi K) (fun i => sA K a i (n + 2)) (rng (n + 1))) :=
      (sum_ext (toSemi K) _ _ (fun i => sum_rng_succ (toSemi K) (fun j => sA K a i j) (n + 2)) _).trans
        (sum_add (toSemi K) _ _ _)
    have eA3 : sum (toSemi K) (fun j => sA K a (n + 1) j) (rng (n + 1 + 2))
        = K.add (K.add (sum (toSemi K) (fun j => sA K a (n + 1) j) (rng (n + 1))) (sA K a (n + 1) (n + 1)))
          (sA K a (n + 1) (n + 2)) := by
      rw [show n + 1 + 2 = n + 1 + 1 + 1 from rfl, sum_rng_succ (toSemi K) _ (n + 1 + 1), sum_rng_succ (toSemi K) _ (n + 1)]
      rfl
    -- the B part
    have eB1 : SB K b (n + 1) = K.add (sum (toSemi K) (fun j => sum (toSemi K) (fun i => sA K b j i) (rng (n + 1))) (rng (n + 1)))
        (sum (toSemi K) (fun i => sA K b (n + 1) i) (rng (n + 1))) :=
      sum_rng_succ (toSemi K) _ (n + 1)
    have eB2 : sum (toSemi K) (fun j => sum (toSemi K) (fun i => sA K b j i) (rng (n + 1))) (rng (n + 1))
        = K.add (SB K b n) (sum (toSemi K) (fun j => sA K b j n) (rng (n + 1))) :=
      (sum_ext (toSemi K) _ _ (fun j => sum_rng_succ (toSemi K) (fun i => sA K b j i) n) _).trans (sum_add (toSemi K) _ _ _)
    -- cancellations
    have c1 : K.add (sum (toSemi K) (fun i => sA K a i (n + 2)) (rng (n + 1)))
        (sum (toSemi K) (fun i => sA K b (n + 1) i) (rng (n + 1))) = K.zero :=
      sum_cancel K _ _ (n + 1) (fun i hi => by
        obtain ⟨k, hk'⟩ := Nat.le.dest (Nat.le_of_lt_succ hi)
        have hk : n = i + k := hk'.symm
        have e := h2 i k (by rw [hk]; exact Nat.lt_succ_self _)
        show K.mul (K.mul (sg K i) (sg K (n + 2))) (a i (n + 2)) = K.neg (K.mul (K.mul (sg K (n + 1)) (sg K i)) (b (n + 1) i))
        rw [show n + 2 = i + k + 2 by rw [hk], show n + 1 = i + k + 1 by rw [hk], e]
        show K.mul (K.mul (sg K i) (K.neg (sg K (i + k + 1)))) (b (i + k + 1) i)
          = K.neg (K.mul (K.mul (sg K (i + k + 1)) (sg K i)) (b (i + k + 1) i))
        lib_ring)
    have c2 : K.add (sum (toSemi K) (fun j => sA K a (n + 1) j) (rng (n + 1)))
        (sum (toSemi K) (fun j => sA K b j n) (rng (n + 1))) = K.zero :=
      sum_cancel K _ _ (n + 1) (fun j hj => by
        have e := h1 j n (Nat.le_of_lt_succ hj) (Nat.lt_succ_self n)
        show K.mul (K.mul (sg K (n + 1)) (sg K j)) (a (n + 1) j) = K.neg (K.mul (K.mul (sg K j) (sg K n)) (b j n))
        rw [e]
        show K.mul (K.mul (K.neg (sg K n)) (sg K j)) (b j n) = K.neg (K.mul (K.mul (sg K j) (sg K n)) (b j n))
        lib_ring)
    have d1 : sA K a (n + 1) (n + 1) = m (n + 1) := by
      unfold sA; rw [h3 (n + 1) (Nat.lt_succ_self _), LibCapCohom.sg_sq]; lib_ring
    have d2 : sA K a (n + 1) (n + 2) = K.neg (m (n + 2)) := by
      unfold sA; rw [h4 (n + 1) (Nat.lt_succ_self _)]
      show K.mul (K.mul (sg K (n + 1)) (K.neg (sg K (n + 1)))) (m (n + 1 + 1)) = K.neg (m (n + 2))
      rw [show K.mul (K.mul (sg K (n + 1)) (K.neg (sg K (n + 1)))) (m (n + 1 + 1))
          = K.neg (K.mul (K.mul (sg K (n + 1)) (sg K (n + 1))) (m (n + 1 + 1))) by lib_ring, LibCapCohom.sg_sq]
      show K.neg (K.mul K.one (m (n + 2))) = K.neg (m (n + 2)); lib_ring
    rw [eA1, eA2, eA3, eB1, eB2, d1, d2]
    have t : K.add (SA K a n) (SB K b n) = sub K (m 0) (m (n + 1)) := ih
    calc _ = K.add (K.add (K.add (SA K a n) (SB K b n))
              (K.add (K.add (sum (toSemi K) (fun i => sA K a i (n + 2)) (rng (n + 1)))
                (sum (toSemi K) (fun i => sA K b (n + 1) i) (rng (n + 1))))
                (K.add (sum (toSemi K) (fun j => sA K a (n + 1) j) (rng (n + 1)))
                  (sum (toSemi K) (fun j => sA K b j n) (rng (n + 1))))))
            (K.add (m (n + 1)) (K.neg (m (n + 2)))) := by lib_ring
      _ = sub K (m 0) (m (n + 2)) := by rw [t, c1, c2]; unfold sub; lib_ring

end LibPrismSum

#print axioms LibPrismSum.sum_cancel
#print axioms LibPrismSum.prism_sum
