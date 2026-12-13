/-
  T330 piece 1167. found/Pnp1167 -- the register bounds S0 and cb exist for a fixed program (route
  (a)-2, PNP_MAP note 91 (c): the hypotheses hE and hcbK of Pnp1164/Pnp1166 ask that S0 bounds the
  effect field eF of every instruction of the program at string 0, and that cb bounds the per-step
  cost of the register stage at every split P = p1 ++ ins :: p2, every register index t < K and
  every remaining width m with w = pc + m; the program code is self-delimiting (Pnp822 decP_encP),
  so the program at string 0 is P itself, and sums over the splits of P and over t < K give the
  bounds: S0of P and cbOf P w K S0, functions of the program alone).

  sumS, sumK: sums over the splits of a list and over t < K. app_nilI, app_assocI, sumS_ge,
  sumK_ge: each term is below the sum. prog_eq: the program at string 0 is P. S0of, cbOf, hE_of,
  hcbK_of: the bounds.
    * app_nilI, app_assocI, sumS_ge, sumK_ge, prog_eq, cmono, hE_of, hcbK_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1132
import found.Pnp822
import found.Pnp957

namespace Found.Pnp1167

open Found.Pnp774 (IIns)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP decP decP_encP)
open Found.Pnp957 (decL)
open Found.Pnp1132 (cRest cCoreP)

def sumS (f : List IIns -> IIns -> Nat) : List IIns -> List IIns -> Nat
  | _, [] => 0
  | acc, i :: r => f acc i + sumS f (acc ++ [i]) r

def sumK (g : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumK g k + g k

theorem app_nilI : forall x : List IIns, x ++ [] = x
  | [] => rfl
  | a :: x => congrArg (List.cons a) (app_nilI x)

theorem app_assocI : forall x y z : List IIns, (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | a :: x, y, z => congrArg (List.cons a) (app_assocI x y z)

theorem sumS_ge (f : List IIns -> IIns -> Nat) : forall (p1 acc : List IIns) (ins : IIns) (p2 : List IIns),
    f (acc ++ p1) ins <= sumS f acc (p1 ++ ins :: p2)
  | [], acc, ins, p2 => by
    show f (acc ++ []) ins <= f acc ins + sumS f (acc ++ [ins]) p2
    rw [app_nilI acc]
    exact Nat.le_add_right _ _
  | a :: p1, acc, ins, p2 => by
    show f (acc ++ a :: p1) ins <= f acc a + sumS f (acc ++ [a]) (p1 ++ ins :: p2)
    have h := sumS_ge f p1 (acc ++ [a]) ins p2
    rw [app_assocI acc [a] p1] at h
    exact Nat.le_trans h (Nat.le_add_left _ _)

theorem sumK_ge (g : Nat -> Nat) : forall (K t : Nat), t < K -> g t <= sumK g K
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, t, h => by
    show g t <= sumK g k + g k
    cases Nat.lt_or_ge t k with
    | inl h' => exact Nat.le_trans (sumK_ge g k t h') (Nat.le_add_right _ _)
    | inr h' =>
      have e : t = k := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      rw [e]
      exact Nat.le_add_left _ _

theorem prog_eq (xs : List (List Bool)) (P q : List IIns) (sP sq : List Bool)
    (h1 : nthS xs 0 = some (encP P sP)) (h2 : nthS xs 0 = some (encP q sq)) : P = q := by
  have e : encP P sP = encP q sq := Option.some.inj (h1.symm.trans h2)
  have l1 : P.length < P.length + q.length + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have l2 : q.length < P.length + q.length + 1 := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  have e2 : some (P, sP) = some (q, sq) :=
    (decP_encP P _ sP l1).symm.trans ((congrArg (decP (P.length + q.length + 1)) e).trans (decP_encP q _ sq l2))
  exact congrArg Prod.fst (Option.some.inj e2)

def S0of (P : List IIns) : Nat := sumS (fun _ ins => Found.Pnp1025.eF ins) [] P

def cbOf (P : List IIns) (w K S0 : Nat) : Nat :=
  sumK (fun t => sumS (fun p1 ins => cCoreP S0 w p1.length p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1)) [] P) K

theorem hE_of (xs : List (List Bool)) (P : List IIns) (sP : List Bool) (hk2 : nthS xs 0 = some (encP P sP)) :
    forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0of P := by
  intro p1 ins p2 sP' h
  rw [prog_eq xs P _ sP sP' hk2 h]
  exact sumS_ge (fun _ ins => Found.Pnp1025.eF ins) p1 [] ins p2

theorem cmono (S0 m w pc : Nat) (p1 : List IIns) (ins : IIns) (t : Nat) (h : m <= w) :
    cCoreP S0 m pc p1 ins t <= cCoreP S0 w pc p1 ins t :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 15 h) _) _) _

theorem hcbK_of (xs : List (List Bool)) (P : List IIns) (sP : List Bool) (hk2 : nthS xs 0 = some (encP P sP))
    (w K S0 : Nat) (s : List Bool) (T : Nat) :
    forall t, t < K -> forall t' p1 ins p2 sP' m, t' < T -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
      (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cbOf P w K S0 := by
  intro t ht t' p1 ins p2 sP' m _ h hpc hw
  have hm : m <= w := by rw [hw]; exact Nat.le_add_left _ _
  rw [hpc, prog_eq xs P _ sP sP' hk2 h]
  refine Nat.le_trans (Nat.add_le_add_right (cmono S0 m w p1.length p1 ins t hm) _) ?_
  refine Nat.le_trans ?_ (sumK_ge _ K t ht)
  exact sumS_ge (fun p1 ins => cCoreP S0 w p1.length p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1)) p1 [] ins p2

end Found.Pnp1167

#print axioms Found.Pnp1167.app_nilI
#print axioms Found.Pnp1167.app_assocI
#print axioms Found.Pnp1167.sumS_ge
#print axioms Found.Pnp1167.sumK_ge
#print axioms Found.Pnp1167.prog_eq
#print axioms Found.Pnp1167.cmono
#print axioms Found.Pnp1167.hE_of
#print axioms Found.Pnp1167.hcbK_of
