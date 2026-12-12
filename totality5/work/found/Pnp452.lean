/-
  T330 piece 452. found/Pnp452 -- an assignment lies in only one region of the switching algorithm
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  A full path of a decision tree that an assignment agrees with is the path it follows (fp_unique),
  and if that path is longer than k the assignment satisfies a long term (long_true). So for each
  DNF the untargeted region (no long term satisfied) and the targeted regions exclude each other,
  and among the targeted ones only the path of the assignment fits. Hence two regions containing the
  same assignment are equal (reg_unique); with Pnp451.cover the regions partition the assignments
  consistent with rho.
    * fp_unique, long_true, reg_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp451

namespace Found.Pnp452

open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Agrees)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp375 (evalDNF_app evalDNF_cons)
open Found.Pnp444 (longT)
open Found.Pnp446 (fullP longF)
open Found.Pnp451 (fp InReg)

theorem fp_unique (a : Nat -> Bool) : forall (T : DT) (q : List (Nat × Bool)), q ∈ fullP T -> Agrees a q -> q = fp a T
  | .leaf _, q, h, _ => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; rfl
    | inr h' => exact nomatch h'
  | .node v l r, q, h, ha => by
    show q = (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l)
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h1
      rw [e] at ha ⊢
      have hv : a v = false := ha.1
      rw [hv]
      exact congrArg (List.cons (v, false)) (fp_unique a l q' hq' ha.2)
    | inr h2 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h2
      rw [e] at ha ⊢
      have hv : a v = true := ha.1
      rw [hv]
      exact congrArg (List.cons (v, true)) (fp_unique a r q' hq' ha.2)

theorem long_true (a : Nat -> Bool) : forall (k : Nat) (T : DT) (q : List (Nat × Bool)), q ∈ fullP T -> Agrees a q ->
    k < q.length -> evalDNF a (longT k T) = true
  | _, .leaf _, q, h, _, hl => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e] at hl; exact absurd hl (Nat.not_succ_le_zero _)
    | inr h' => exact nomatch h'
  | 0, .node _ _ _, _, _, _, _ => rfl
  | k + 1, .node v l r, q, h, ha, hl => by
    show evalDNF a ((longT k l).map (List.cons (false, v)) ++ (longT k r).map (List.cons (true, v))) = true
    rw [evalDNF_app, evalDNF_cons, evalDNF_cons]
    show ((!(a v)) && evalDNF a (longT k l) || (a v && evalDNF a (longT k r))) = true
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h1
      rw [e] at ha hl
      have hv : a v = false := ha.1
      rw [hv, long_true a k l q' hq' ha.2 (Nat.lt_of_succ_lt_succ hl)]
      try rfl
    | inr h2 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h2
      rw [e] at ha hl
      have hv : a v = true := ha.1
      rw [hv, long_true a k r q' hq' ha.2 (Nat.lt_of_succ_lt_succ hl)]
      try rfl

theorem pair_eq (x y : List (Nat × Bool) × List Bool) (b : Bool) (p : List (Nat × Bool))
    (h : x = y) : (p ++ x.1, b :: x.2) = (p ++ y.1, b :: y.2) := by
  rw [h]

/-- Two regions containing the same assignment are equal. -/
theorem reg_unique (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm1 pm2 : List (Nat × Bool) × List Bool), InReg k a Ds rho pm1 -> InReg k a Ds rho pm2 -> pm1 = pm2
  | [], _, pm1, pm2, h1, h2 => by
    have e1 : pm1 = ([], []) := h1
    have e2 : pm2 = ([], []) := h2
    rw [e1, e2]
  | D :: Ds, rho, pm1, pm2, h1, h2 => by
    cases h1 with
    | inl u1 =>
      obtain ⟨p1, e1, l1, r1⟩ := u1
      cases h2 with
      | inl u2 =>
        obtain ⟨p2, e2, _, r2⟩ := u2
        rw [e1, e2]
        exact pair_eq p1 p2 false [] (reg_unique k a Ds rho p1 p2 r1 r2)
      | inr t2 =>
        obtain ⟨q, _, hq, ha, _, _⟩ := t2
        have hm := mem_filtB _ _ q hq
        have ht := long_true a k (ct D rho) q hm.1 ha (Nat.le_of_ble_eq_true hm.2)
        rw [l1] at ht
        cases ht
    | inr t1 =>
      obtain ⟨q1, p1, hq1, ha1, e1, r1⟩ := t1
      cases h2 with
      | inl u2 =>
        obtain ⟨_, _, l2, _⟩ := u2
        have hm := mem_filtB _ _ q1 hq1
        have ht := long_true a k (ct D rho) q1 hm.1 ha1 (Nat.le_of_ble_eq_true hm.2)
        rw [l2] at ht
        cases ht
      | inr t2 =>
        obtain ⟨q2, p2, hq2, ha2, e2, r2⟩ := t2
        have eq1 := fp_unique a (ct D rho) q1 (mem_filtB _ _ q1 hq1).1 ha1
        have eq2 := fp_unique a (ct D rho) q2 (mem_filtB _ _ q2 hq2).1 ha2
        have eq : q1 = q2 := eq1.trans eq2.symm
        rw [← eq] at r2
        rw [e1, e2, ← eq]
        exact pair_eq p1 p2 true q1 (reg_unique k a Ds (updL rho q1) p1 p2 r1 r2)

end Found.Pnp452

#print axioms Found.Pnp452.fp_unique
#print axioms Found.Pnp452.long_true
#print axioms Found.Pnp452.pair_eq
#print axioms Found.Pnp452.reg_unique
