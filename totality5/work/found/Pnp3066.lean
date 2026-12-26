/-
  T330 piece 3066. found/Pnp3066 -- chain 3, step C3-7 s4 (TLA9f-7, route R2): equality of two coefficient vectors as
  a TL term. eqLT a b checks that the lengths agree and runs a listrec over a against the reverse of b, comparing the
  last element of a with the last element of b first (eq_run); its value is true exactly when the two lists are equal
  (eqLT_iff). This is the comparison x^(p^k) mod g = x of the Frobenius test.
    * beq_self, eq_of_beq, eqL, eqL_self, eq_of_eqL, appN, stepE, eqLT, eq_run, eqLT_iff.
  CIC dependence: none.
-/
import found.Pnp2989
import found.Pnp2986
namespace Found.Pnp3066
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT andT den_beq den_and)
open Found.Pnp2989 (lenT revT hdT tlT den_len den_rev revS)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem eq_of_beq : forall m n : Nat, Nat.beq m n = true -> m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (eq_of_beq m n h)

/-- equality of two lists of the same length, last elements last. -/
def eqL : List Nat -> List Nat -> Bool
  | [], [] => true
  | x :: a, y :: b => eqL a b && Nat.beq x y
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem and_l : forall u v : Bool, (u && v) = true -> u = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : forall u v : Bool, (u && v) = true -> v = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem eqL_self : forall a : List Nat, eqL a a = true
  | [] => rfl
  | x :: a => by
    show (eqL a a && Nat.beq x x) = true
    rw [eqL_self a, beq_self x]
    rfl

theorem eq_of_eqL : forall a b : List Nat, eqL a b = true -> a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have h1 := eq_of_eqL a b (and_l _ _ h)
    have h2 := eq_of_beq x y (and_r _ _ h)
    rw [h1, h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem appN : forall (x y z : List Nat), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (b :: ·) (appN x y z)

theorem app_nilN : forall x : List Nat, x ++ [] = x
  | [] => rfl
  | b :: x => congrArg (b :: ·) (app_nilN x)

section
variable {G : List Ty}

abbrev SE : Ty := .prod .bool (.list .nat)

/-- one comparison step in the context (acc, head, tail). -/
def stepE : Tm (SE :: .nat :: .list .nat :: G) SE :=
  .pair (andT (.fst (.var .z)) (beqT (.var (.s .z)) (hdT .zero (.snd (.var .z))))) (tlT (.snd (.var .z)))

/-- equality of two nat lists as a TL term. -/
def eqLT (a b : Tm G (.list .nat)) : Tm G .bool :=
  andT (beqT (lenT a) (lenT b)) (.fst (.listrec a (.pair .tt (revT b)) stepE))

theorem eq_run (r : Env G) : forall (a b c l : List Nat), a.length = b.length -> l = revS b ++ c ->
    lrec ((true, l) : Ty.D SE) (fun x tl s => den (G := SE :: .nat :: .list .nat :: G) stepE
      (.cons (t := SE) s (.cons (t := .nat) x (.cons (t := .list .nat) tl r)))) a = (eqL a b, c)
  | [], [], _, l, _, hlb => by
    show ((true, l) : Ty.D SE) = (true, _)
    rw [hlb]
    rfl
  | x :: a, y :: b, c, l, h, hlb => by
    have hl : a.length = b.length := Nat.succ.inj h
    have e : l = revS b ++ (y :: c) := hlb.trans (appN (revS b) [y] c)
    refine (congrArg (fun s : Ty.D SE => den (G := SE :: .nat :: .list .nat :: G) stepE
      (.cons (t := SE) s (.cons (t := .nat) x (.cons (t := .list .nat) a r)))) (eq_run r a b (y :: c) l hl e)).trans ?_
    show ((den (G := SE :: .nat :: .list .nat :: G) (andT (.fst (.var .z)) (beqT (.var (.s .z)) (hdT .zero (.snd (.var .z)))))
      (.cons (t := SE) ((eqL a b, y :: c) : Ty.D SE) (.cons (t := .nat) x (.cons (t := .list .nat) a r)))), c) = _
    rw [den_and, den_beq]
    rfl
  | [], _ :: _, _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, _, h, _ => Nat.noConfusion h

/-- **the TL equality test is true exactly on equal lists.** -/
theorem eqLT_iff (a b : Tm G (.list .nat)) (r : Env G) : den (eqLT a b) r = true <-> den a r = den b r := by
  have run : forall h : (den a r).length = (den b r).length,
      den (.fst (.listrec a (.pair .tt (revT b)) stepE)) r = eqL (den a r) (den b r) := fun h => by
    show (lrec ((true, den (revT b) r) : Ty.D SE) _ (den a r)).1 = _
    exact congrArg Prod.fst (eq_run r (den a r) (den b r) [] (den (revT b) r) h ((den_rev b r).trans (app_nilN _).symm))
  constructor
  · intro h
    have h1 : Nat.beq (den a r).length (den b r).length = true := by
      have q := and_l _ _ ((den_and _ _ r).symm.trans h)
      rw [den_beq, den_len, den_len] at q
      exact q
    have hl := eq_of_beq _ _ h1
    have h2 := and_r _ _ ((den_and _ _ r).symm.trans h)
    rw [run hl] at h2
    exact eq_of_eqL _ _ h2
  · intro h
    have hl : (den a r).length = (den b r).length := congrArg List.length h
    refine (den_and _ _ r).trans ?_
    rw [den_beq, den_len, den_len, run hl, h, beq_self]
    exact eqL_self (den b r)

end

end Found.Pnp3066

#print axioms Found.Pnp3066.beq_self
#print axioms Found.Pnp3066.eq_of_beq
#print axioms Found.Pnp3066.and_l
#print axioms Found.Pnp3066.and_r
#print axioms Found.Pnp3066.eqL_self
#print axioms Found.Pnp3066.eq_of_eqL
#print axioms Found.Pnp3066.appN
#print axioms Found.Pnp3066.app_nilN
#print axioms Found.Pnp3066.eq_run
#print axioms Found.Pnp3066.eqLT_iff
