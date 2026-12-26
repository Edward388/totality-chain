/-
  T330 piece 3118. found/Pnp3118 -- chain 3, step C3-7 s4 (TLA9f-13, route R2): window 4's irreducibility test on value
  lists. AccIrrB.irrB K F E h checks, for every degree d from 1 to |h| - 1 and every monic mb ++ [1] with mb a vector of
  length d over E, that the remainder of h ++ [1] modulo it is not all zero. Over K = znR q the zero test of any field
  structure F is the value test val = 0 (isZ_val, from the two laws of a zero test), so allZ, noDiv, upTo and irrB have
  value forms allZN, noDivN, upToN, irrBN on lists of natural numbers, with division divN of Pnp3116 and the generic
  vector lists AccQElems.vecs taken over Nat (mapV_vecs). vl_irrB: irrB over znR q is irrBN on the value lists, so a
  TL term for irrBN decides exactly window 4's test, whose soundness irr_of_irrB gives irreducibility.
    * beq0, isZ_val, allZN, vl_allZ, noDivN, mapV, vl_noDiv, mapV_app, mapV_pre, mapV_vcat, mapV_vecs, upToN, vl_upTo,
      vl_app, irrBN, vl_irrB.
  CIC dependence: none.
-/
import lib.acc.AccIrrB
import found.Pnp3116
namespace Found.Pnp3118
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl len_vl divN vl_divM)
open LibAccQElems (pre vcat vecs)
open LibKumUnits (app)

theorem beq0 : forall v : Nat, Nat.beq v 0 = true -> v = 0
  | 0, _ => rfl
  | _ + 1, h => Bool.noConfusion h

/-- the zero test of any field structure over znR q is the value test. -/
theorem isZ_val (q : Nat) (Z : Found.Mot60.ZTest (znR q)) (a : ZN q) : Z.isZ a = Nat.beq a.val 0 := by
  cases h : Nat.beq a.val 0 with
  | true =>
    have e : a = (znR q).zero := LibMod.ext q (beq0 a.val h)
    rw [e]
    exact Z.zero
  | false =>
    cases h2 : Z.isZ a with
    | false => rfl
    | true =>
      have e : a.val = 0 := congrArg Subtype.val (Z.sound a h2)
      rw [e] at h
      exact Bool.noConfusion h

/-- every value is zero. -/
def allZN : List Nat -> Bool
  | [] => true
  | a :: l => cond (Nat.beq a 0) (allZN l) false

theorem vl_allZ (q : Nat) (F : ResEuclid.FieldT (znR q)) : forall l : List (ZN q),
    LibAccIrrB.allZ (znR q) F l = allZN (vl q l)
  | [] => rfl
  | a :: l => by
    show cond (F.Z.isZ a) (LibAccIrrB.allZ (znR q) F l) false = cond (Nat.beq a.val 0) (allZN (vl q l)) false
    rw [isZ_val q F.Z a, vl_allZ q F l]

/-- no monic mb ++ [1] with mb in the list leaves remainder zero, on values. -/
def noDivN (q : Nat) (g : List Nat) : List (List Nat) -> Bool
  | [] => true
  | mb :: M => cond (allZN (divN q mb g).2) false (noDivN q g M)

/-- the value lists of a list of lists. -/
def mapV (q : Nat) : List (List (ZN q)) -> List (List Nat)
  | [] => []
  | v :: V => vl q v :: mapV q V

theorem vl_noDiv (q : Nat) (F : ResEuclid.FieldT (znR q)) (g : List (ZN q)) : forall M : List (List (ZN q)),
    LibAccIrrB.noDiv (znR q) F g M = noDivN q (vl q g) (mapV q M)
  | [] => rfl
  | mb :: M => by
    show cond (LibAccIrrB.allZ (znR q) F (MonicDiv.divM (znR q) mb g).2) false (LibAccIrrB.noDiv (znR q) F g M) =
      cond (allZN (divN q (vl q mb) (vl q g)).2) false (noDivN q (vl q g) (mapV q M))
    rw [vl_allZ q F, (vl_divM q mb g).2, vl_noDiv q F g M]

theorem mapV_app (q : Nat) : forall A B : List (List (ZN q)), mapV q (app A B) = app (mapV q A) (mapV q B)
  | [], _ => rfl
  | a :: A, B => congrArg (List.cons (vl q a)) (mapV_app q A B)

theorem mapV_pre (q : Nat) (c : ZN q) : forall V : List (List (ZN q)), mapV q (pre c V) = pre c.val (mapV q V)
  | [] => rfl
  | v :: V => congrArg (List.cons (c.val :: vl q v)) (mapV_pre q c V)

theorem mapV_vcat (q : Nat) (V : List (List (ZN q))) : forall E : List (ZN q),
    mapV q (vcat V E) = vcat (mapV q V) (vl q E)
  | [] => rfl
  | c :: E => by
    show mapV q (app (pre c V) (vcat V E)) = app (pre c.val (mapV q V)) (vcat (mapV q V) (vl q E))
    rw [mapV_app, mapV_pre, mapV_vcat q V E]

theorem mapV_vecs (q : Nat) (E : List (ZN q)) : forall n : Nat, mapV q (vecs E n) = vecs (vl q E) n
  | 0 => rfl
  | n + 1 => by
    show mapV q (vcat (vecs E n) E) = vcat (vecs (vl q E) n) (vl q E)
    rw [mapV_vcat, mapV_vecs q E n]

/-- the test for all degrees 1..n, on values. -/
def upToN (q : Nat) (E : List Nat) (g : List Nat) : Nat -> Bool
  | 0 => true
  | d + 1 => cond (noDivN q g (vecs E (d + 1))) (upToN q E g d) false

theorem vl_upTo (q : Nat) (F : ResEuclid.FieldT (znR q)) (E g : List (ZN q)) : forall n : Nat,
    LibAccIrrB.upTo (znR q) F E g n = upToN q (vl q E) (vl q g) n
  | 0 => rfl
  | d + 1 => by
    show cond (LibAccIrrB.noDiv (znR q) F g (vecs E (d + 1))) (LibAccIrrB.upTo (znR q) F E g d) false =
      cond (noDivN q (vl q g) (vecs (vl q E) (d + 1))) (upToN q (vl q E) (vl q g) d) false
    rw [vl_noDiv, mapV_vecs, vl_upTo q F E g d]

theorem vl_app (q : Nat) : forall l m : List (ZN q), vl q (l ++ m) = vl q l ++ vl q m
  | [], _ => rfl
  | a :: l, m => congrArg (List.cons a.val) (vl_app q l m)

/-- **the irreducibility test on values** (h ++ [1] with the value of 1 in znR q). -/
def irrBN (q : Nat) (E : List Nat) : List Nat -> Bool
  | [] => true
  | a :: h => upToN q E ((a :: h) ++ [md (q + 1) 1]) h.length

/-- **window 4's test over znR q is irrBN on the value lists.** -/
theorem vl_irrB (q : Nat) (F : ResEuclid.FieldT (znR q)) (E : List (ZN q)) : forall h : List (ZN q),
    LibAccIrrB.irrB (znR q) F E h = irrBN q (vl q E) (vl q h)
  | [] => rfl
  | a :: h => by
    show LibAccIrrB.upTo (znR q) F E ((a :: h) ++ [(znR q).one]) h.length =
      upToN q (vl q E) ((a.val :: vl q h) ++ [md (q + 1) 1]) (vl q h).length
    rw [vl_upTo, vl_app, len_vl]
    rfl

end Found.Pnp3118

#print axioms Found.Pnp3118.beq0
#print axioms Found.Pnp3118.isZ_val
#print axioms Found.Pnp3118.vl_allZ
#print axioms Found.Pnp3118.vl_noDiv
#print axioms Found.Pnp3118.mapV_app
#print axioms Found.Pnp3118.mapV_pre
#print axioms Found.Pnp3118.mapV_vcat
#print axioms Found.Pnp3118.mapV_vecs
#print axioms Found.Pnp3118.vl_upTo
#print axioms Found.Pnp3118.vl_app
#print axioms Found.Pnp3118.vl_irrB
