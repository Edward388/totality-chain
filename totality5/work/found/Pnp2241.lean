/-
  T330 piece 2241. found/Pnp2241 -- a Boolean-indexed clause family as a polynomial (gap reduction,
  window 5 side).

  An index y in {0,1}^m names a clause of c literals: literal i has sign sgn i y and reads the table tb at
  the position pl L pos i y = genL L (fun j => pos i j y) (L position bits). Every sign and position bit is
  a Boolean function of the index; their multilinear extensions have degree at most 1 in every coordinate
  (mle_per), so the clause polynomial famW (clS over these literals, the table read through its
  multilinear extension) has degree at most c (1 + L) in every coordinate (per_famW). At a Boolean index
  its value is one or zero according as the clause is false or true under tb (fam_cube). So famW vanishes
  on the Boolean cube exactly when every indexed clause is satisfied, the input of the gap theorem
  (Pnp2240).
    * genL, len_genL, genL_map, allP_genL, famL, len_famL, allP_famL, famW, per_famW, satI, fam_cube.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2240

namespace Found.Pnp2241

set_option autoImplicit false

open DetChain
open Found.Pnp8 (pol)
open Found.Pnp2225 (embB lit_emb emb_mul not_or')
open Found.Pnp2226 (mleR mle_bool)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (AllP mle_per)
open Found.Pnp2236 (litS litS_emb clS per_clS)

def genL {α : Type} : Nat -> (Nat -> α) -> List α
  | 0, _ => []
  | n + 1, f => f n :: genL n f

theorem len_genL {α : Type} (f : Nat -> α) : forall n, (genL n f).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_genL f n)

theorem genL_map {α β : Type} (f : Nat -> α) (h : α -> β) : forall n, (genL n f).map h = genL n (fun j => h (f j))
  | 0 => rfl
  | n + 1 => congrArg (List.cons (h (f n))) (genL_map f h n)

theorem allP_genL {α : Type} (P : α -> Prop) (f : Nat -> α) (hf : forall j, P (f j)) : forall n, AllP P (genL n f)
  | 0 => True.intro
  | n + 1 => And.intro (hf n) (allP_genL P f hf n)

variable {R : Type} (K : CRing R)

/-- The literals of the family: sign and position bits as multilinear extensions of index functions. -/
def famL (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) :
    Nat -> List ((List R -> R) × List (List R -> R))
  | 0 => []
  | i + 1 => (mleR K m (fun y => embB K (sgn i y)), genL L (fun j => mleR K m (fun y => embB K (pos i j y)))) ::
      famL m L sgn pos i

theorem len_famL (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) :
    forall c, (famL K m L sgn pos c).length = c
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (len_famL m L sgn pos c)

theorem allP_famL (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) :
    forall c, AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2) (famL K m L sgn pos c)
  | 0 => True.intro
  | c + 1 => And.intro
      (And.intro (mle_per K m _) (allP_genL _ _ (fun _ => mle_per K m _) L))
      (allP_famL m L sgn pos c)

/-- The clause polynomial of the family, reading the table tb through its multilinear extension. -/
def famW (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (c : Nat) (x : List R) : R :=
  clS K L (fun z => embB K (tb z)) (famL K m L sgn pos c) x

theorem per_famW (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (c : Nat) : PerVar K (c * (1 + L)) m (famW K m L sgn pos tb c) := by
  have h := per_clS K L (fun z => embB K (tb z)) m (famL K m L sgn pos c) (allP_famL K m L sgn pos c)
  rw [len_famL] at h
  exact h

/-- The indexed clause is satisfied by tb. -/
def satI (L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (y : List Bool) : Nat -> Bool
  | 0 => false
  | i + 1 => pol (sgn i y) (tb (genL L (fun j => pos i j y))) || satI L sgn pos tb y i

theorem fam_cube (m L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (y : List Bool) (hy : y.length = m) : forall c,
    famW K m L sgn pos tb c (y.map (embB K)) = embB K (!(satI L sgn pos tb y c))
  | 0 => rfl
  | c + 1 => by
    show K.mul (litS K (mleR K m (fun y => embB K (sgn c y)) (y.map (embB K)))
        (mleR K L (fun z => embB K (tb z)) ((genL L (fun j => mleR K m (fun y => embB K (pos c j y)))).map (fun g => g (y.map (embB K))))))
        (famW K m L sgn pos tb c (y.map (embB K))) =
      embB K (!(pol (sgn c y) (tb (genL L (fun j => pos c j y))) || satI L sgn pos tb y c))
    rw [fam_cube m L sgn pos tb y hy c, mle_bool K m _ y hy, genL_map]
    have e : genL L (fun j => mleR K m (fun y => embB K (pos c j y)) (y.map (embB K))) =
        (genL L (fun j => pos c j y)).map (embB K) := by
      rw [genL_map]
      exact congrArg (genL L) rfl |>.trans (by
        show genL L (fun j => mleR K m (fun y => embB K (pos c j y)) (y.map (embB K))) = genL L (fun j => embB K (pos c j y))
        exact genL_congr L (fun j => mle_bool K m _ y hy))
    rw [e, mle_bool K L _ _ (len_genL _ L), litS_emb K, lit_emb K, emb_mul K, not_or']
  where
    genL_congr {α : Type} : forall (n : Nat) {f g : Nat -> α}, (forall j, f j = g j) -> genL n f = genL n g
      | 0, _, _, _ => rfl
      | n + 1, _, _, h => by show _ :: _ = _ :: _; rw [h n, genL_congr n h]

end Found.Pnp2241

#print axioms Found.Pnp2241.genL
#print axioms Found.Pnp2241.len_genL
#print axioms Found.Pnp2241.genL_map
#print axioms Found.Pnp2241.allP_genL
#print axioms Found.Pnp2241.famL
#print axioms Found.Pnp2241.len_famL
#print axioms Found.Pnp2241.allP_famL
#print axioms Found.Pnp2241.famW
#print axioms Found.Pnp2241.per_famW
#print axioms Found.Pnp2241.satI
#print axioms Found.Pnp2241.fam_cube
