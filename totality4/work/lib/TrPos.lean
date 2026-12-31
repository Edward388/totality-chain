/-
  lib/TrPos.lean — T46 shared library (G1645b): positivity of the trace form of ℤ[ζ_ℓ].
  Σ_{i,j<m} (s_i − s_j)² = 2(m·Q − S²) (Q = Σ s_i², S = Σ s_i) in any commutative ring; over ℤ this gives
  ℓQ − S² ≥ Q ≥ 0, and Tr(A·σ_{−1}A) = 0 ⇒ A = 0.

    inner         Σ_j (s_i − s_j)² = m s_i² + Q − 2 s_i S
    lagr2         Σ_i Σ_j (s_i − s_j)² = 2(mQ − S²)
    nn_sum_zero   nonnegative terms with zero sum are zero
    tr_zero_imp   Tr(A·σ_{−1}A) = 0 ⇒ A = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrClosed
import lib.IntOrder

namespace LibTrPos
open DetChain LibRing LibSum LibSemi

section Gen
variable {R : Type} (K : CRing R)

def sq (x : R) : R := K.mul x x

theorem inner (m : Nat) (s : Nat → R) (i : Nat) :
    sum (toSemi K) (fun j => sq K (sub K (s i) (s j))) (rng m)
      = K.add (K.add (K.mul (castN K m) (sq K (s i))) (sum (toSemi K) (fun j => sq K (s j)) (rng m)))
          (K.neg (K.mul (K.add K.one K.one) (K.mul (s i) (sum (toSemi K) s (rng m))))) := by
  rw [sum_ext (toSemi K) _ (fun j => K.add (K.add (sq K (s i)) (sq K (s j))) (K.mul (K.neg (K.add (s i) (s i))) (s j))) (fun j => by
      unfold sq sub; generalize s i = a; generalize s j = b; lib_ring)]
  refine (sum_add (toSemi K) _ _ _).trans ?_
  have h1 := (sum_add (toSemi K) (fun _ => sq K (s i)) (fun j => sq K (s j)) (rng m)).trans
    (congrArg (fun u => K.add u (sum (toSemi K) (fun j => sq K (s j)) (rng m))) (LibTraceQ.sum_c K (sq K (s i)) m))
  have h2 := (mul_sum (toSemi K) (K.neg (K.add (s i) (s i))) s (rng m)).symm
  show K.add (sum (toSemi K) _ (rng m)) (sum (toSemi K) _ (rng m)) = _
  refine (congr (congrArg K.add h1) h2).trans ?_
  generalize castN K m = c
  generalize sum (toSemi K) (fun j => sq K (s j)) (rng m) = Q; generalize sum (toSemi K) s (rng m) = S
  unfold sq; generalize s i = a
  show K.add (K.add (K.mul c (K.mul a a)) Q) (K.mul (K.neg (K.add a a)) S) = _
  lib_ring

theorem lagr2 (m : Nat) (s : Nat → R) :
    sum (toSemi K) (fun i => sum (toSemi K) (fun j => sq K (sub K (s i) (s j))) (rng m)) (rng m)
      = K.mul (K.add K.one K.one) (K.add (K.mul (castN K m) (sum (toSemi K) (fun j => sq K (s j)) (rng m)))
          (K.neg (K.mul (sum (toSemi K) s (rng m)) (sum (toSemi K) s (rng m))))) := by
  rw [sum_ext (toSemi K) _ _ (fun i => inner K m s i)]
  refine (sum_add (toSemi K) _ _ _).trans ?_
  have h1 := (sum_add (toSemi K) (fun i => K.mul (castN K m) (sq K (s i))) (fun _ => sum (toSemi K) (fun j => sq K (s j)) (rng m)) (rng m)).trans
    (congr (congrArg K.add (mul_sum (toSemi K) (castN K m) (fun i => sq K (s i)) (rng m)).symm)
      (LibTraceQ.sum_c K (sum (toSemi K) (fun j => sq K (s j)) (rng m)) m))
  have h2 := (LibSum.sum_neg K (fun i => K.mul (K.add K.one K.one) (K.mul (s i) (sum (toSemi K) s (rng m)))) (rng m)).trans
    (congrArg K.neg ((mul_sum (toSemi K) (K.add K.one K.one) (fun i => K.mul (s i) (sum (toSemi K) s (rng m))) (rng m)).symm.trans
      (congrArg (K.mul (K.add K.one K.one)) (sum_mul (toSemi K) (sum (toSemi K) s (rng m)) s (rng m)).symm)))
  show K.add (sum (toSemi K) _ (rng m)) (sum (toSemi K) _ (rng m)) = _
  refine (congr (congrArg K.add h1) h2).trans ?_
  generalize castN K m = c; generalize sum (toSemi K) (fun j => sq K (s j)) (rng m) = Q; generalize sum (toSemi K) s (rng m) = S
  show K.add (K.add (K.mul c Q) (K.mul c Q)) (K.neg (K.mul (K.add K.one K.one) (K.mul S S))) = _
  lib_ring

end Gen

def NN (x : Int) : Prop := ∃ k : Nat, x = Int.ofNat k

theorem nn_add {x y : Int} (hx : NN x) (hy : NN y) : NN (LibInt.intR.add x y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [ha, hb]; rfl⟩

theorem nn_sq (x : Int) : NN (sq LibInt.intR x) := LibIntOrder.sq_nonneg' x

theorem nn_sum {A : Type} (f : A → Int) : ∀ l : List A, (∀ x, x ∈ l → NN (f x)) → NN (sum (toSemi LibInt.intR) f l)
  | [], _ => ⟨0, rfl⟩
  | x :: l, h => nn_add (h x (List.Mem.head _)) (nn_sum f l (fun y hy => h y (List.Mem.tail _ hy)))

theorem nn_add_zero {x y : Int} (hx : NN x) (hy : NN y) (h : LibInt.intR.add x y = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  rw [ha, hb] at h
  have h' : a + b = 0 := Int.ofNat.inj h
  rw [ha]
  cases a with
  | zero => rfl
  | succ a => rw [Nat.succ_add] at h'; exact Nat.noConfusion h'

theorem nn_sum_zero {A : Type} (f : A → Int) : ∀ l : List A, (∀ x, x ∈ l → NN (f x)) →
    sum (toSemi LibInt.intR) f l = 0 → ∀ x, x ∈ l → f x = 0
  | [], _, _, _, hx => nomatch hx
  | y :: l, h, hs, x, hx => by
    have hn := nn_sum f l (fun z hz => h z (List.Mem.tail _ hz))
    have hy : f y = 0 := nn_add_zero (h y (List.Mem.head _)) hn hs
    cases hx with
    | head => exact hy
    | tail _ hx' =>
      have hs' : sum (toSemi LibInt.intR) f l = 0 := by
        have e : LibInt.intR.add (f y) (sum (toSemi LibInt.intR) f l) = 0 := hs
        rw [hy] at e
        refine Eq.trans ?_ e
        generalize sum (toSemi LibInt.intR) f l = u
        show u = LibInt.intR.add LibInt.intR.zero u; lib_ring
      exact nn_sum_zero f l (fun z hz => h z (List.Mem.tail _ hz)) hs' x hx'

open LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibTracePhi in
/-- **Tr(A·σ_{−1}A) = 0 ⇒ A = 0.** -/
theorem tr_zero_imp (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n)
    (h : trP n ((phiR n).mul A (sig n (n + 1) A)) = 0) : A = (phiR n).zero := by
  have hT := LibTrClosed.tr_closed n hn hl A
  have hL := lagr2 LibInt.intR (n + 1) (coeff LibInt.intR n A)
  rw [LibTracePhi.castN_int] at hL
  have key : LibInt.intR.add (LibInt.intR.add (sum (toSemi LibInt.intR) (fun j => sq LibInt.intR (coeff LibInt.intR n A j)) (rng (n + 1)))
        (sum (toSemi LibInt.intR) (fun j => sq LibInt.intR (coeff LibInt.intR n A j)) (rng (n + 1))))
      (sum (toSemi LibInt.intR) (fun i => sum (toSemi LibInt.intR) (fun j => sq LibInt.intR (sub LibInt.intR (coeff LibInt.intR n A i) (coeff LibInt.intR n A j))) (rng (n + 1))) (rng (n + 1)))
      = LibInt.intR.add (trP n ((phiR n).mul A (sig n (n + 1) A))) (trP n ((phiR n).mul A (sig n (n + 1) A))) := by
    rw [hL, hT]
    show _ = LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add (Int.ofNat (n + 1)) LibInt.intR.one) _) _)
      (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add (Int.ofNat (n + 1)) LibInt.intR.one) _) _)
    unfold sq
    generalize Int.ofNat (n + 1) = c
    generalize sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1)) = S
    generalize sum (toSemi LibInt.intR) (fun i => LibInt.intR.mul (coeff LibInt.intR n A i) (coeff LibInt.intR n A i)) (rng (n + 1)) = Q
    lib_ring
  rw [h] at key
  have hQn : NN (sum (toSemi LibInt.intR) (fun j => sq LibInt.intR (coeff LibInt.intR n A j)) (rng (n + 1))) :=
    nn_sum _ _ (fun j _ => nn_sq _)
  have hD : NN (sum (toSemi LibInt.intR) (fun i => sum (toSemi LibInt.intR) (fun j => sq LibInt.intR (sub LibInt.intR (coeff LibInt.intR n A i) (coeff LibInt.intR n A j))) (rng (n + 1))) (rng (n + 1))) :=
    nn_sum _ _ (fun i _ => nn_sum _ _ (fun j _ => nn_sq _))
  have h2Q := nn_add_zero (nn_add hQn hQn) hD key
  have hQ := nn_add_zero hQn hQn h2Q
  refine tp_ext LibInt.intR n _ _ (fun i hi => ?_)
  have hsq := nn_sum_zero _ _ (fun j _ => nn_sq (coeff LibInt.intR n A j)) hQ i (LibFFInst.mem_rng_of (n + 1) i (Nat.lt_succ_of_le hi))
  have c0 : coeff LibInt.intR n (phiR n).zero i = 0 := coeff_build LibInt.intR n _ i hi
  rw [c0]
  cases LibInt.int_noZD _ _ hsq with
  | inl e => exact e
  | inr e => exact e

end LibTrPos

#print axioms LibTrPos.inner
#print axioms LibTrPos.lagr2
#print axioms LibTrPos.nn_sum_zero
#print axioms LibTrPos.tr_zero_imp

#print axioms LibTrPos.nn_add
#print axioms LibTrPos.nn_sq
#print axioms LibTrPos.nn_sum
#print axioms LibTrPos.nn_add_zero
