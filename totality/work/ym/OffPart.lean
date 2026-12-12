/-
  ym/OffPart — T27, cycle 85 (correlation decay, step 6): the reaching case — the rest carries the off-support part of q.
    onv sp q / offv sp q     the part of q on / off the support sp;  q = onv + offv, sp covers onv, offv avoids sp
    even_off                 evenAll (selS (p + q) P S) ⇒ evenAll (selS (offv sp q) P (S \ C))   (C, sp from p)
    GM_reach                 GM t (p + q) P S ≤ t^|C| · GM t (offv sp q) P (S \ C)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MonoSub

namespace OffPart

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cCov S2cSplit S2cDec S2cFinal

def onv : List Nat → List Nat → List Nat
  | _, [] => []
  | [], _ :: q => 0 :: onv [] q
  | a :: s, x :: q => (if a = 0 then 0 else x) :: onv s q

def offv : List Nat → List Nat → List Nat
  | _, [] => []
  | [], x :: q => x :: offv [] q
  | a :: s, x :: q => (if a = 0 then x else 0) :: offv s q

theorem split_q : ∀ (s q : List Nat), zadd (onv s q) (offv s q) = q
  | _, [] => by cases ‹List Nat› <;> rfl
  | [], x :: q => by show (0 + x) :: zadd (onv [] q) (offv [] q) = x :: q; rw [Nat.zero_add, split_q [] q]
  | a :: s, x :: q => by
    show ((if a = 0 then 0 else x) + (if a = 0 then x else 0)) :: zadd (onv s q) (offv s q) = x :: q
    rw [split_q s q]
    cases a
    · show (0 + x) :: q = x :: q; rw [Nat.zero_add]
    · show (x + 0) :: q = x :: q; rfl

theorem cov_onv : ∀ (s q : List Nat), covers s (onv s q)
  | _, [] => by cases ‹List Nat› <;> trivial
  | [], _ :: q => ⟨rfl, cov_onv [] q⟩
  | a :: s, x :: q => ⟨fun h => by
      cases a with
      | zero => exact absurd rfl h
      | succ a => exact fun e => Nat.noConfusion e, cov_onv s q⟩

theorem avoid_offv : ∀ (s q : List Nat), avoid s (offv s q)
  | _, [] => by cases ‹List Nat› <;> trivial
  | [], _ :: _ => trivial
  | a :: s, x :: q => ⟨fun ha => by
      show (if a = 0 then x else 0) = 0
      rw [FiniteRecChain.ite_neg' _ _ ha], avoid_offv s q⟩

theorem total_split (p q : List Nat) (P : List (List Nat)) (S : List Bool) (hm : P.length = S.length) :
    selS (zadd p q) P S = zadd (zadd (selS p P (iter P S p P.length).1) (onv (iter P S p P.length).2 q))
      (selS (offv (iter P S p P.length).2 q) P (diffB S (iter P S p P.length).1)) := by
  have hC : (iter P S p P.length).1.length = P.length := iter_len P S p hm _
  have hSC : S.length = (iter P S p P.length).1.length := by rw [hC, hm]
  have hle := iter_le P S p hm P.length
  generalize (iter P S p P.length).1 = C at hC hSC hle ⊢
  generalize (iter P S p P.length).2 = sp
  rw [← zadd_nil_r (zadd p q), selS_split (zadd p q) [] P S C hm hSC hle, selS_shift p q P C,
    show selS (offv sp q) P (diffB S C) = zadd (selS [] P (diffB S C)) (offv sp q) from selS_shift [] (offv sp q) P (diffB S C)]
  conv => lhs; rw [← split_q sp q]
  generalize selS p P C = A
  generalize selS [] P (diffB S C) = B
  generalize onv sp q = u
  generalize offv sp q = v
  rw [zadd_assoc, zadd_assoc, zadd_assoc, zadd_comm B v]

theorem total_disj (p q : List Nat) (P : List (List Nat)) (S : List Bool) (hm : P.length = S.length) :
    disj (zadd (selS p P (iter P S p P.length).1) (onv (iter P S p P.length).2 q))
      (selS (offv (iter P S p P.length).2 q) P (diffB S (iter P S p P.length).1)) := by
  have hcl := comp_closed P S p hm
  have hcov := iter_cov P S p P.length
  generalize (iter P S p P.length).1 = C at hcl hcov ⊢
  generalize (iter P S p P.length).2 = sp at hcl hcov ⊢
  exact disj_of sp _ _ (cov_add sp _ _ (cov_selS sp p P C hcov.1 hcov.2) (cov_onv sp q))
    (avoid_selS sp _ P _ (avoid_offv sp q) (rest_of_closed P S C sp hcl))

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Reaching case: the (p+q)-term of S is at most t^|C| times the (off-part of q)-term of the rest.** -/
theorem GM_reach (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (p q : List Nat) (P : List (List Nat)) (S : List Bool)
    (hm : P.length = S.length) :
    O.le (GM K t (zadd p q) P S)
      (K.mul (pwR K t (cnt (iter P S p P.length).1))
        (GM K t (offv (iter P S p P.length).2 q) P (diffB S (iter P S p P.length).1))) := by
  have hC : (iter P S p P.length).1.length = P.length := iter_len P S p hm _
  have hSC : S.length = (iter P S p P.length).1.length := by rw [hC, hm]
  have hle := iter_le P S p hm P.length
  have ts := total_split p q P S hm
  have td := total_disj p q P S hm
  have ha := pw_nn K O h1 t ht (cnt (iter P S p P.length).1)
  have hb := pw_nn K O h1 t ht (cnt (diffB S (iter P S p P.length).1))
  rw [GM_eq K t (zadd p q) P S hm, GM_eq K t _ P _ (by rw [len_diffB S _ hSC, hm]), ts, evenAll_disj _ _ td,
    cnt_split S _ hSC hle, pwR_add]
  generalize pwR K t (cnt (iter P S p P.length).1) = a at ha ⊢
  generalize pwR K t (cnt (diffB S (iter P S p P.length).1)) = b at hb ⊢
  generalize evenAll (zadd (selS p P (iter P S p P.length).1) (onv (iter P S p P.length).2 q)) = A
  generalize evenAll (selS (offv (iter P S p P.length).2 q) P (diffB S (iter P S p P.length).1)) = B
  have hB : O.le K.zero (ind K B) := by
    cases B
    · exact O.le_refl _
    · exact h1
  cases A
  · show O.le (K.mul (K.mul a b) K.zero) _
    rw [DetChain.mul_zero K]
    exact O.mul_nonneg _ _ ha (O.mul_nonneg _ _ hb hB)
  · show O.le (K.mul (K.mul a b) (ind K B)) _
    rw [K.mul_assoc]; exact O.le_refl _

end Main

end OffPart
#print axioms OffPart.onv
#print axioms OffPart.offv
#print axioms OffPart.split_q
#print axioms OffPart.cov_onv
#print axioms OffPart.avoid_offv
#print axioms OffPart.total_split
#print axioms OffPart.total_disj
#print axioms OffPart.GM_reach
