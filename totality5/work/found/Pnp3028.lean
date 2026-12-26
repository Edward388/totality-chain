/-
  T330 piece 3028. found/Pnp3028 -- H67 route (i), MagU piece MU1a: the least-count choice of a round as a TL term.
  One round of OPS Theorem 4 keeps the candidate with the least approximate count (amin of Pnp2636). The hit counts
  are at most the number of seeds, so a count is a TL natural number; a candidate is a pair (count, payload). The left
  fold of aminA is one list recursion over the reversed list (lrec_foldl), and aminT computes amin fst (den_aminT).
    * foldlS, lrec_foldl, amin_foldl, selT, aminAT, aminT, den_sel, den_aminAT, den_aminT.
  CIC dependence: none.
-/
import found.Pnp3025
import found.Pnp2636
import found.Pnp2986
namespace Found.Pnp3028
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bleT den_ble)
open Found.Pnp2987 (Rn lift ren wk1 lrec_congr den_ren)
open Found.Pnp2989 (revT revS den_rev)
open Found.Pnp3025 (lrec_app1)
open Found.Pnp2636 (aminA amin)

/-- the left fold. -/
def foldlS {A B : Type} (g : A -> B -> A) : A -> List B -> A
  | a, [] => a
  | a, x :: l => foldlS g (g a x) l

theorem lrec_foldl {A B : Type} (g : A -> B -> A) : forall (l : List B) (z : A),
    lrec z (fun x _ acc => g acc x) (revS l) = foldlS g z l
  | [], _ => rfl
  | x :: l, z => by
    show lrec z (fun x _ acc => g acc x) (revS l ++ [x]) = foldlS g (g z x) l
    rw [lrec_app1 (fun x acc => g acc x) z x (revS l)]
    exact lrec_foldl g l (g z x)

theorem amin_foldl {X : Type} (A : X -> Nat) : forall (b : X) (l : List X),
    aminA A b l = foldlS (fun b y => cond (Nat.ble (A b) (A y)) b y) b l
  | _, [] => rfl
  | b, y :: ys => amin_foldl A (cond (Nat.ble (A b) (A y)) b y) ys

variable {G : List Ty} {T : Ty}

abbrev CT (T : Ty) : Ty := .prod .nat T

/-- the selection step in the context (acc, y, rest). -/
def selT : Tm (CT T :: CT T :: .list (CT T) :: G) (CT T) :=
  .ite (bleT (.fst (.var .z)) (.fst (.var (.s .z)))) (.var .z) (.var (.s .z))

def aminAT (b : Tm G (CT T)) (l : Tm G (.list (CT T))) : Tm G (CT T) := .listrec (revT l) b selT

theorem bite_cond {A : Type} (x y : A) : forall c : Bool, bite x y c = cond c x y
  | true => rfl
  | false => rfl

theorem den_sel (r : Env G) (acc y : Ty.D (CT T)) (tl : List (Ty.D (CT T))) :
    den selT (Env.cons (t := CT T) acc (Env.cons (t := CT T) y (Env.cons (t := .list (CT T)) tl r))) =
      cond (Nat.ble acc.1 y.1) acc y := by
  show bite acc y (den (bleT (.fst (.var .z)) (.fst (.var (.s .z))))
    (Env.cons (t := CT T) acc (Env.cons (t := CT T) y (Env.cons (t := .list (CT T)) tl r)))) = _
  rw [den_ble, bite_cond]
  rfl

theorem den_aminAT (b : Tm G (CT T)) (l : Tm G (.list (CT T))) (r : Env G) :
    den (aminAT b l) r = aminA (fun p : Ty.D (CT T) => p.1) (den b r) (den l r) := by
  show lrec (den b r) (fun y tl acc => den selT (Env.cons (t := CT T) acc (Env.cons (t := CT T) y
    (Env.cons (t := .list (CT T)) tl r)))) (den (revT l) r) = _
  refine (lrec_congr (A := Ty.D (CT T)) (B := Ty.D (CT T)) (den b r) _
    (fun y _ acc => cond (Nat.ble acc.1 y.1) acc y) (fun y tl acc => den_sel r acc y tl) _).trans ?_
  rw [den_rev]
  exact (lrec_foldl (fun (b y : Nat × Ty.D T) => cond (Nat.ble b.1 y.1) b y) (den l r) (den b r)).trans
    (amin_foldl (fun p : Nat × Ty.D T => p.1) (den b r) (den l r)).symm

/-- the least-count candidate, y0 on the empty list. -/
def aminT (y0 : Tm G (CT T)) (l : Tm G (.list (CT T))) : Tm G (CT T) :=
  .listcase l y0 (aminAT (.var .z) (.var (.s .z)))

/-- **the TL term computes amin on the counts.** -/
theorem den_aminT (y0 : Tm G (CT T)) (l : Tm G (.list (CT T))) (r : Env G) :
    den (aminT y0 l) r = amin (fun p : Ty.D (CT T) => p.1) (den y0 r) (den l r) := by
  show lcase (den y0 r) (fun a tl => den (aminAT (.var .z) (.var (.s .z)))
    (Env.cons (t := CT T) a (Env.cons (t := .list (CT T)) tl r))) (den l r) = _
  cases den l r with
  | nil => rfl
  | cons a tl => exact den_aminAT (.var .z) (.var (.s .z)) _

end Found.Pnp3028

#print axioms Found.Pnp3028.lrec_foldl
#print axioms Found.Pnp3028.amin_foldl
#print axioms Found.Pnp3028.bite_cond
#print axioms Found.Pnp3028.den_sel
#print axioms Found.Pnp3028.den_aminAT
#print axioms Found.Pnp3028.den_aminT
