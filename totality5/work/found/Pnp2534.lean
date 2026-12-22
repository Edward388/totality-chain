/-
  T330 piece 2534. found/Pnp2534 -- W37 attack (pp), step 4b: chunked inputs as substitutions.
  Walls avoided: as Pnp2526 (W53; Tardos-Barrington 1998 Lemma 3, original checked). The blocks of their Lemma 3 are
  found here inside consecutive chunks of s variables: chunk j holds variables j*s .. j*s + s - 1. An input is built
  from the earlier chunks' values cs (functions of the absolute variable), the current chunk read from y at the
  relative index v - o, and true beyond (xinC). The same input is the substitution sigC applied to y: earlier chunks
  and later variables are constants, the current chunk is the new variable v - o, always below s (sig_rng). So an
  F_3 character sum P in n variables, evaluated on the chunked input, is the character sum subL n (sigC ...) P in the
  s chunk variables (chunk_sum), of no larger degree (deg_sub).
    * xinC, sigC, xs_sig, sub_rng, sig_rng, chunk_sum, deg_sub.
  CIC dependence: none.
-/
import found.Pnp2532
import found.Pnp2519
namespace Found.Pnp2534
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2469 (sumF)
open Found.Pnp2519 (ltB ltB_t ltB_f)
open Found.Pnp2528 (xs sv subL subC cnt cnt_sub sum_sub)
open Found.Pnp2532 (DegL sumF_ext)

/-- The chunked input: earlier chunks cs, the current chunk from y (relative index), true beyond. -/
def xinC (s : Nat) : Nat -> List (Nat -> Bool) -> (Nat -> Bool) -> Nat -> Bool
  | o, [], y, v => cond (ltB v (o + s)) (y (v - o)) true
  | o, c :: cs, y, v => cond (ltB v (o + s)) (c v) (xinC s (o + s) cs y v)

/-- The same input as a substitution. -/
def sigC (s : Nat) : Nat -> List (Nat -> Bool) -> Nat -> Sum Bool Nat
  | o, [], v => cond (ltB v (o + s)) (Sum.inr (v - o)) (Sum.inl true)
  | o, c :: cs, v => cond (ltB v (o + s)) (Sum.inl (c v)) (sigC s (o + s) cs v)

theorem xs_sig (s : Nat) (y : Nat -> Bool) (v : Nat) : forall (cs : List (Nat -> Bool)) (o : Nat),
    xs (sigC s o cs) y v = xinC s o cs y v
  | [], o => by
    show sv y (cond (ltB v (o + s)) (Sum.inr (v - o)) (Sum.inl true)) = cond (ltB v (o + s)) (y (v - o)) true
    cases ltB v (o + s) <;> rfl
  | c :: cs, o => by
    show sv y (cond (ltB v (o + s)) (Sum.inl (c v)) (sigC s (o + s) cs v)) =
      cond (ltB v (o + s)) (c v) (xinC s (o + s) cs y v)
    cases ltB v (o + s) with
    | true => rfl
    | false => exact xs_sig s y v cs (o + s)

theorem sub_rng : forall (o t s : Nat), o + t < o + s -> (o + t) - o = t /\ t < s
  | 0, t, s, h => ⟨by rw [Nat.zero_add]; rfl, by rw [Nat.zero_add, Nat.zero_add] at h; exact h⟩
  | o + 1, t, s, h => by
    have h' : o + t < o + s := by
      rw [Nat.succ_add, Nat.succ_add] at h; exact Nat.lt_of_succ_lt_succ h
    have ih := sub_rng o t s h'
    refine ⟨?_, ih.2⟩
    rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih.1

/-- The new variables of sigC are below s. -/
theorem sig_rng (s : Nat) : forall (cs : List (Nat -> Bool)) (o v j : Nat), o <= v -> sigC s o cs v = Sum.inr j -> j < s
  | [], o, v, j, hv, h => by
    cases e : ltB v (o + s) with
    | true =>
      have h' : (Sum.inr (v - o) : Sum Bool Nat) = Sum.inr j := by
        have q : sigC s o [] v = cond (ltB v (o + s)) (Sum.inr (v - o)) (Sum.inl true) := rfl
        rw [q, e] at h; exact h
      have hj : v - o = j := Sum.inr.inj h'
      have ⟨t, ht⟩ := Nat.le.dest hv
      rw [← ht] at e
      have q := sub_rng o t s (ltB_t _ _ e)
      rw [← hj, ← ht, q.1]; exact q.2
    | false =>
      have q : sigC s o [] v = cond (ltB v (o + s)) (Sum.inr (v - o)) (Sum.inl true) := rfl
      rw [q, e] at h; cases h
  | c :: cs, o, v, j, _, h => by
    have q : sigC s o (c :: cs) v = cond (ltB v (o + s)) (Sum.inl (c v)) (sigC s (o + s) cs v) := rfl
    cases e : ltB v (o + s) with
    | true => rw [q, e] at h; cases h
    | false =>
      rw [q, e] at h
      exact sig_rng s cs (o + s) v j (ltB_f _ _ e) h

/-- **A character sum on a chunked input is a character sum in the chunk variables.** -/
theorem chunk_sum (n s : Nat) (cs : List (Nat -> Bool)) (y : Nat -> Bool) (P : List (Prod Z3 (Nat -> Bool))) :
    sumF n P (xinC s 0 cs y) = sumF s (subL n (sigC s 0 cs) P) y := by
  rw [← sum_sub n s (sigC s 0 cs) y (fun i j _ e => sig_rng s cs 0 i j (Nat.zero_le i) e) P]
  exact sumF_ext n _ _ (fun v _ => (xs_sig s y v cs 0).symm) P

/-- The substituted sum has no larger degree. -/
theorem deg_sub (n s d : Nat) (sg : Nat -> Sum Bool Nat) : forall P : List (Prod Z3 (Nat -> Bool)),
    DegL n d P -> DegL s d (subL n sg P)
  | [], _ => trivial
  | p :: P, h => ⟨Nat.le_trans (cnt_sub s n sg p.2) h.1, deg_sub n s d sg P h.2⟩

end Found.Pnp2534

#print axioms Found.Pnp2534.xs_sig
#print axioms Found.Pnp2534.sub_rng
#print axioms Found.Pnp2534.sig_rng
#print axioms Found.Pnp2534.chunk_sum
#print axioms Found.Pnp2534.deg_sub
