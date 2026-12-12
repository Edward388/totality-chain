/-
  T330 piece 484. found/Pnp484 -- the computed region depends only on the variables of the DNFs
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the region test of
  a bit list and of the renamed assignment agree).

  If every variable on every path of the tree T lies in S and the assignments a, a' agree on S, they
  follow the same path (fp_congr) and agree on the long-path DNF (long_congr). Hence, when every
  term of every DNF of Ds has its variables in S, the computed region pmOf of Pnp479 is the same
  for a and a' (pmOf_congr), and so is the region test regT of Pnp483 (regT_congr).
    * fp_congr, long_congr, pmOf_congr, regT_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp483
import found.Pnp452
import found.Pnp391
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp365
import found.Pnp444
import found.Pnp451
import found.Pnp469
import found.Pnp479

namespace Found.Pnp484

open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp344 (updL)
open Found.Pnp365 (get)
open Found.Pnp391 (PathV ct_in pnode)
open Found.Pnp444 (longT)
open Found.Pnp451 (fp fp_full fp_agrees long_fp)
open Found.Pnp452 (long_true)
open Found.Pnp469 (Choice)
open Found.Pnp479 (pmOf)
open Found.Pnp483 (regT bool_ext)

theorem fp_congr (S : Nat -> Prop) (a a' : Nat -> Bool) (hag : forall u, S u -> a u = a' u) :
    forall T : DT, PathV S T -> fp a T = fp a' T
  | .leaf _, _ => rfl
  | .node v l r, h => by
    have ⟨hv, hl, hr⟩ := pnode S v l r h
    show (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l) = (match a' v with
      | true => (v, true) :: fp a' r
      | false => (v, false) :: fp a' l)
    rw [hag v hv, fp_congr S a a' hag r hr, fp_congr S a a' hag l hl]

theorem long_congr (a a' : Nat -> Bool) (k : Nat) (T : DT) (ef : fp a T = fp a' T) :
    evalDNF a (longT k T) = evalDNF a' (longT k T) :=
  bool_ext _ _
    (fun h => by
      have l1 := long_fp a k T h
      rw [ef] at l1
      exact long_true a' k T (fp a' T) (fp_full a' T) (fp_agrees a' T) l1)
    (fun h => by
      have l1 := long_fp a' k T h
      rw [← ef] at l1
      exact long_true a k T (fp a T) (fp_full a T) (fp_agrees a T) l1)

/-- The computed region depends only on the variables of the DNFs. -/
theorem pmOf_congr (k : Nat) (S : Nat -> Prop) (a a' : Nat -> Bool) (hag : forall u, S u -> a u = a' u) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool),
    (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> S u) -> pmOf k a Ds rho = pmOf k a' Ds rho
  | [], _, _ => rfl
  | D :: Ds, rho, hD => by
    have hD1 : forall t, t ∈ D -> forall u, u ∈ vs t -> S u := hD D (List.Mem.head Ds)
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> forall u, u ∈ vs t -> S u :=
      fun D' h' => hD D' (List.Mem.tail D h')
    have hT : PathV S (ct D rho) := ct_in S D hD1 rho
    have ef := fp_congr S a a' hag (ct D rho) hT
    have el := long_congr a a' k (ct D rho) ef
    have ih1 := pmOf_congr k S a a' hag Ds rho hD'
    have ih2 := pmOf_congr k S a a' hag Ds (updL rho (fp a' (ct D rho))) hD'
    show (match evalDNF a (longT k (ct D rho)) with
      | false => ((pmOf k a Ds rho).1, false :: (pmOf k a Ds rho).2)
      | true => (fp a (ct D rho) ++ (pmOf k a Ds (updL rho (fp a (ct D rho)))).1,
          true :: (pmOf k a Ds (updL rho (fp a (ct D rho)))).2)) =
      (match evalDNF a' (longT k (ct D rho)) with
      | false => ((pmOf k a' Ds rho).1, false :: (pmOf k a' Ds rho).2)
      | true => (fp a' (ct D rho) ++ (pmOf k a' Ds (updL rho (fp a' (ct D rho)))).1,
          true :: (pmOf k a' Ds (updL rho (fp a' (ct D rho)))).2))
    rw [el, ef, ih1, ih2]

theorem regT_congr (k : Nat) (S : Nat -> Prop) (a a' : Nat -> Bool) (hag : forall u, S u -> a u = a' u)
    (Ds : List DNF) (hD : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> S u) (x : Choice) :
    regT k Ds x a = regT k Ds x a' := by
  show Found.Pnp449.eqTR x ((x.1.1, (pmOf k a Ds (get x.1.1)).1), (pmOf k a Ds (get x.1.1)).2) =
    Found.Pnp449.eqTR x ((x.1.1, (pmOf k a' Ds (get x.1.1)).1), (pmOf k a' Ds (get x.1.1)).2)
  rw [pmOf_congr k S a a' hag Ds (get x.1.1) hD]

end Found.Pnp484

#print axioms Found.Pnp484.fp_congr
#print axioms Found.Pnp484.long_congr
#print axioms Found.Pnp484.pmOf_congr
#print axioms Found.Pnp484.regT_congr
