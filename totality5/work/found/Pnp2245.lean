/-
  T330 piece 2245. found/Pnp2245 -- the clause family read through an arbitrary low-degree reader
  (gap reduction, window 5 side: the table is read through the polynomial P attached to the proof oracle,
  not only through the multilinear extension of a Boolean table).

  clQ L Q c x multiplies the falseness terms of the literals of c, each literal reading Q at its position
  functions. If Q composed with any L functions of degree at most 1 in every coordinate has degree at most
  D in every coordinate, the clause polynomial has degree at most |c| (1 + D) (per_clQ). famG is the family
  of Pnp2241 read through Q (per_famG: degree at most c (1 + D)). If Q agrees on Boolean points with a
  Boolean table tb, at a Boolean index famG is one or zero according as the indexed clause is false or true
  under tb (famG_cube), as for the multilinear reader. With Pnp2244 (per_compM) Q may be evM L P for P with
  DegLe d L P, with D = L (d + 1) (per_famP).
    * clQ, per_clQ, famG, per_famG, famG_cube, per_famP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2244

namespace Found.Pnp2245

set_option autoImplicit false

open DetChain
open Found.Pnp8 (pol)
open Found.Pnp2225 (embB lit_emb emb_mul not_or')
open Found.Pnp2226 (mleR mle_bool)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (AllP per_const per_mul)
open Found.Pnp2236 (litS litS_emb per_litS)
open Found.Pnp2241 (genL len_genL genL_map famL len_famL allP_famL satI)
open Found.Pnp2242 (genL_congr)
open Found.Pnp2244 (MP evM DegLe per_compM len_map')

variable {R : Type} (K : CRing R)

/-- The clause polynomial with the reader Q. -/
def clQ (Q : List R -> R) : List ((List R -> R) × List (List R -> R)) -> List R -> R
  | [], _ => K.one
  | l :: c, x => K.mul (litS K (l.1 x) (Q (l.2.map (fun g => g x)))) (clQ Q c x)

theorem per_clQ (L D m : Nat) (Q : List R -> R)
    (hQ : forall gs : List (List R -> R), AllP (PerVar K 1 m) gs -> gs.length = L -> PerVar K D m (fun x => Q (gs.map (fun g => g x)))) :
    forall c : List ((List R -> R) × List (List R -> R)),
    AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2 /\ l.2.length = L) c -> PerVar K (c.length * (1 + D)) m (clQ K Q c)
  | [], _ => per_const K _ K.one m
  | l :: c, h => by
    have a := per_mul K (1 + D) (c.length * (1 + D)) m _ _
      (per_litS K D m l.1 _ h.1.1 (hQ l.2 h.1.2.1 h.1.2.2)) (per_clQ L D m Q hQ c h.2)
    have e : 1 + D + c.length * (1 + D) = (c.length + 1) * (1 + D) := by rw [Nat.succ_mul, Nat.add_comm]
    rw [e] at a
    exact a

theorem allP_famL' (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) :
    forall c, AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2 /\ l.2.length = L) (famL K m L sgn pos c)
  | 0 => True.intro
  | c + 1 => And.intro
      (And.intro (allP_famL K m L sgn pos (c + 1)).1.1 (And.intro (allP_famL K m L sgn pos (c + 1)).1.2 (len_genL _ L)))
      (allP_famL' m L sgn pos c)

/-- The family polynomial with the reader Q. -/
def famG (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (Q : List R -> R)
    (c : Nat) (x : List R) : R :=
  clQ K Q (famL K m L sgn pos c) x

theorem per_famG (m L D : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (Q : List R -> R)
    (hQ : forall gs : List (List R -> R), AllP (PerVar K 1 m) gs -> gs.length = L -> PerVar K D m (fun x => Q (gs.map (fun g => g x))))
    (c : Nat) : PerVar K (c * (1 + D)) m (famG K m L sgn pos Q c) := by
  have h := per_clQ K L D m Q hQ (famL K m L sgn pos c) (allP_famL' K m L sgn pos c)
  rw [len_famL] at h
  exact h

theorem famG_cube (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (Q : List R -> R)
    (tb : List Bool -> Bool) (hQ : forall z : List Bool, z.length = L -> Q (z.map (embB K)) = embB K (tb z))
    (y : List Bool) (hy : y.length = m) : forall c,
    famG K m L sgn pos Q c (y.map (embB K)) = embB K (!(satI L sgn pos tb y c))
  | 0 => rfl
  | c + 1 => by
    show K.mul (litS K (mleR K m (fun y => embB K (sgn c y)) (y.map (embB K)))
        (Q ((genL L (fun j => mleR K m (fun y => embB K (pos c j y)))).map (fun g => g (y.map (embB K))))))
        (famG K m L sgn pos Q c (y.map (embB K))) =
      embB K (!(pol (sgn c y) (tb (genL L (fun j => pos c j y))) || satI L sgn pos tb y c))
    rw [famG_cube m L sgn pos Q tb hQ y hy c, mle_bool K m _ y hy, genL_map]
    have e : genL L (fun j => mleR K m (fun y => embB K (pos c j y)) (y.map (embB K))) =
        (genL L (fun j => pos c j y)).map (embB K) := by
      rw [genL_map]
      exact genL_congr L _ _ (fun j _ => mle_bool K m _ y hy)
    rw [e, hQ _ (len_genL _ L), litS_emb K, lit_emb K, emb_mul K, not_or']

/-- The reader evM L P of a polynomial with DegLe d. -/
theorem per_famP (m L d : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (P : MP R L)
    (hP : DegLe (R := R) d L P) (c : Nat) : PerVar K (c * (1 + L * (d + 1))) m (famG K m L sgn pos (evM K L P) c) :=
  per_famG K m L (L * (d + 1)) sgn pos (evM K L P) (fun gs hg hl => per_compM K d m L P gs hP hg hl) c

end Found.Pnp2245

#print axioms Found.Pnp2245.clQ
#print axioms Found.Pnp2245.per_clQ
#print axioms Found.Pnp2245.allP_famL'
#print axioms Found.Pnp2245.famG
#print axioms Found.Pnp2245.per_famG
#print axioms Found.Pnp2245.famG_cube
#print axioms Found.Pnp2245.per_famP
