/-
  lib/TlatTpSplit.lean — T46 shared library: for p = q + 2 prime the lattice Hecke operator T_p
  (lib/HeckeLattice.Tlat with n + 1 = p) splits as U_p + B_p: the p + 1 valid triples of determinant p are
  (1, b, p) for b < p and (p, 0, 1) (lib/TlatTrBp.shape), matched with i ∈ rng (p + 1) by phi.
    dec_iff, rng_ext    decide respects ↔; sums over rng n respect equality below n
    phi, phi_valid      the matching i ↦ (1, i, p) (i < p), (p, 0, 1) (i = p); every phi i is valid
    tp_split            T_p g = U_p g + B_p g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrBp
import lib.TlatUp

namespace LibTlatTpSplit
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckeAct LibHeckeSum LibHeckeBox LibLegSum
  LibTlatBd LibTlatUp LibTlatTrBp LibRelSum

theorem dec_iff {p q : Prop} [Decidable p] [Decidable q] (h1 : p → q) (h2 : q → p) : decide p = decide q := by
  cases hp : decide p with
  | true => exact (decide_eq_true (h1 (of_decide_eq_true hp))).symm
  | false =>
    cases hq : decide q with
    | true => exact absurd (h2 (of_decide_eq_true hq)) (of_decide_eq_false hp)
    | false => rfl

/-- The matching of rng (p + 1) with the valid triples of determinant p. -/
def phi (q i : Nat) : Tri := cond (decide (i < q + 2)) (1, i, q + 2) (q + 2, 0, 1)

theorem phi_lt (q i : Nat) (h : i < q + 2) : phi q i = (1, i, q + 2) := by
  unfold phi; rw [decide_eq_true h]; rfl

theorem phi_last (q : Nat) : phi q (q + 2) = (q + 2, 0, 1) := by
  unfold phi; rw [decide_eq_false (Nat.lt_irrefl _)]; rfl

theorem phi_valid (q i : Nat) : validB (q + 1) (phi q i) = true := by
  unfold phi
  cases hc : decide (i < q + 2) with
  | true => exact valid_mk (x := (1, i, q + 2)) (Nat.one_mul _) (of_decide_eq_true hc)
  | false => exact valid_mk (x := (q + 2, 0, 1)) (Nat.mul_one _) (Nat.zero_lt_succ 0)

theorem ne_last (q i : Nat) : ((q + 2, 0, 1) : Tri) ≠ (1, i, q + 2) := fun h =>
  Nat.noConfusion (Nat.succ.inj (congrArg Prod.fst h))

section
variable {V : Type} (K : CRing V)

theorem rng_ext (f g : Nat → V) : ∀ n, (∀ i, i < n → f i = g i) → sum (toSemi K) f (rng n) = sum (toSemi K) g (rng n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ, sum_rng_succ, rng_ext f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **T_p = U_p + B_p** for p = q + 2 prime. -/
theorem tp_split (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (g : V × V → V) (ω : V × V) :
    Tlat K (q + 1) g ω = K.add (Up K q g ω) (Bd K (q + 2) g ω) := by
  have eL : sum (toSemi K) (fun i => g (actC K (Ut (phi q i)) ω)) (rng (q + 3))
      = K.add (Up K q g ω) (Bd K (q + 2) g ω) := by
    rw [sum_rng_succ, phi_last]
    refine congrArg (fun t => K.add t (g (actC K (Ut (q + 2, 0, 1)) ω))) ?_
    exact rng_ext K _ _ (q + 2) (fun i hi => by rw [phi_lt q i hi]; rfl)
  rw [← eL]
  show sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB (q + 1) x)) (g (actC K (Ut x) ω))) (box (q + 1 + 2)) = _
  refine (rel_sum' (toSemi K) (fun i y => decide (y = phi q i)) (rng (q + 3)) (box (q + 1 + 2)) _ _
    (fun i => ?_) (fun y => ?_) (fun i y hr => ?_)).symm
  · have hb : sum (toSemi K) (fun y => indK (toSemi K) (decide (y = phi q i))) (box (q + 1 + 2)) = K.one := by
      unfold phi
      cases hc : decide (i < q + 2) with
      | true =>
        exact onehot_box (toSemi K) (q + 1 + 2) 1 i (q + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          (Nat.lt_succ_of_lt (of_decide_eq_true hc)) (Nat.lt_succ_self _)
      | false =>
        exact onehot_box (toSemi K) (q + 1 + 2) (q + 2) 0 1 (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
          (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    rw [hb]; show K.mul K.one _ = _; lib_ring
  · obtain ⟨A, B, D⟩ := y
    cases hv : validB (q + 1) (A, B, D) with
    | false =>
      show K.mul _ (K.mul (indK (toSemi K) false) _) = K.mul (indK (toSemi K) false) _
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
    | true =>
      have hs : sum (toSemi K) (fun i => indK (toSemi K) (decide ((A, B, D) = phi q i))) (rng (q + 3)) = K.one := by
        rw [sum_rng_succ, phi_last]
        rcases shape q hP A B D hv with ⟨hA, hB, hD⟩ | ⟨hA, hD⟩
        · subst hA; subst hB; subst hD
          rw [rng_ext K _ (fun _ => K.zero) (q + 2) (fun i hi => by
            rw [phi_lt q i hi, decide_eq_false (ne_last q i)]; rfl), show sum (toSemi K) (fun _ => K.zero) (rng (q + 2)) = K.zero from sum_zero (toSemi K) _,
            decide_eq_true rfl]
          show K.add K.zero K.one = K.one; lib_ring
        · subst hA; subst hD
          have hB : B < q + 2 := (valid_spec hv).2
          rw [rng_ext K _ (fun i => indK (toSemi K) (decide (i = B))) (q + 2) (fun i hi => by
            rw [phi_lt q i hi, dec_iff (fun h => (congrArg (fun t : Tri => t.2.1) h).symm) (fun h => by subst h; rfl)]),
            onehot_rng (toSemi K) B (q + 2) hB, decide_eq_false (fun h => ne_last q B h.symm)]
          show K.add K.one K.zero = K.one; lib_ring
      rw [hs]; show K.mul K.one _ = _; lib_ring
  · have e : y = phi q i := of_decide_eq_true hr
    subst e
    rw [phi_valid]; show _ = K.mul K.one _; lib_ring
end

end LibTlatTpSplit

#print axioms LibTlatTpSplit.dec_iff
#print axioms LibTlatTpSplit.phi_valid
#print axioms LibTlatTpSplit.ne_last
#print axioms LibTlatTpSplit.rng_ext
#print axioms LibTlatTpSplit.tp_split

#print axioms LibTlatTpSplit.phi_lt
#print axioms LibTlatTpSplit.phi_last
