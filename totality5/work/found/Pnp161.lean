/-
  T330 piece 161. found/Pnp161 -- the trees of the layer induction (proof complexity ladder,
  step 3: bounded-depth Frege).

  Board N, restrictions rs i (level i, rs 0 the empty one), literal decoder dc (dc v = some (i, j)
  for the variable "pigeon i in hole j"). Level 0: a literal gets the tree "ask pigeon i" with
  leaf (j' == j) below the answer j' (litT); other formulas a false leaf. Level i + 1: a formula of
  depth at most i keeps its tree restricted by the new pairs of rs (i + 1) (newP); a disjunction
  orL l of depth i + 1 gets the canonical tree, over the free pigeons and holes of rs (i + 1), of
  the restricted DNF made of the branches of its members labelled by their polarities (dnf),
  and andL l the same with dualL l. The evaluation is Tv D A s := (s, pol A) in brs (tree D A).
  Proved: depth_dual, pol_dual, cmpT_dual, tree_dual (a formula and its dual have the same tree),
  so Tv D (dual A) s holds exactly when (s, !pol A) is a branch of tree D A (tv_dual).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp160

namespace Found.Pnp161

open Found.Pnp65 (selN)
open Found.Pnp119 (cm)
open Found.Pnp132 (Fm dual dualL depth depthL)
open Found.Pnp134 (dual_dual dualL_dual)
open Found.Pnp136 (MT brs)
open Found.Pnp139 (bsel restr)
open Found.Pnp141 (mkCh ct)
open Found.Pnp143 (tp)
open Found.Pnp144 (mB)
open Found.Pnp146 (rmap)
open Found.Pnp153 (PgU HlU)

def bEq : Bool -> Bool -> Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

/-- The pair lists of the branches with label b. -/
def lab (b : Bool) : List (List (Nat × Nat) × Bool) -> List (List (Nat × Nat))
  | [] => []
  | x :: xs => bsel (bEq x.2 b) (x.1 :: lab b xs) (lab b xs)

def pol : Fm -> Bool
  | .lit _ b => b
  | .orL _ => true
  | .andL _ => false

def dnf (tr : Fm -> MT) (l : List Fm) : List (List (Nat × Nat)) := cm (fun B => lab (pol B) (brs (tr B))) l

section
variable (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat))

def litT (v : Nat) : MT := match dc v with
  | none => .leaf false
  | some (i, j) => .qp i (mkCh (fun j' => .leaf (Nat.beq j' j)) (HlU N (rs 0)))

/-- The new pairs at level i + 1: pairs of rs (i + 1) on pigeons free in rs i. -/
def newS (i : Nat) (x : Nat) : Nat := selN (mB N (rs i) x) N (rs (i + 1) x)
def newP (i : Nat) : List (Nat × Nat) := tp N (newS N rs i) (N + 1)

def ctAt (i : Nat) (F : List (List (Nat × Nat))) : MT :=
  ct (PgU N (rs i)) (HlU N (rs i)) (rmap (tp N (rs i) (N + 1)) F) []

def cmpT (i : Nat) (tr : Fm -> MT) : Fm -> MT
  | .lit _ _ => .leaf false
  | .orL l => ctAt N rs (i + 1) (dnf tr l)
  | .andL l => ctAt N rs (i + 1) (dnf tr (dualL l))

def base : Fm -> MT
  | .lit v _ => litT N rs dc v
  | .orL _ => .leaf false
  | .andL _ => .leaf false

def tree : Nat -> Fm -> MT
  | 0, A => base N rs dc A
  | i + 1, A => bsel (Nat.ble (depth A) i) (restr (newP N rs i) (tree i A)) (cmpT N rs i (tree i) A)

def Tv (D : Nat) (A : Fm) (s : List (Nat × Nat)) : Prop := (s, pol A) ∈ brs (tree N rs dc D A)

end

mutual
theorem depth_dual : forall f : Fm, depth (dual f) = depth f
  | .lit _ _ => rfl
  | .orL l => by
    show depthL (dualL l) + 1 = depthL l + 1
    rw [depthL_dual l]
  | .andL l => by
    show depthL (dualL l) + 1 = depthL l + 1
    rw [depthL_dual l]
theorem depthL_dual : forall l : List Fm, depthL (dualL l) = depthL l
  | [] => rfl
  | f :: l => by
    show Nat.max (depth (dual f)) (depthL (dualL l)) = Nat.max (depth f) (depthL l)
    rw [depth_dual f, depthL_dual l]
end

theorem pol_dual : forall f : Fm, pol (dual f) = !(pol f)
  | .lit _ _ => rfl
  | .orL _ => rfl
  | .andL _ => rfl

theorem cmpT_dual (N : Nat) (rs : Nat -> Nat -> Nat) (i : Nat) (tr : Fm -> MT) : forall f : Fm,
    cmpT N rs i tr (dual f) = cmpT N rs i tr f
  | .lit _ _ => rfl
  | .orL l => by
    show ctAt N rs (i + 1) (dnf tr (dualL (dualL l))) = ctAt N rs (i + 1) (dnf tr l)
    rw [dualL_dual l]
  | .andL _ => rfl

theorem tree_dual (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) :
    forall (i : Nat) (f : Fm), tree N rs dc i (dual f) = tree N rs dc i f
  | 0, .lit _ _ => rfl
  | 0, .orL _ => rfl
  | 0, .andL _ => rfl
  | i + 1, f => by
    show bsel (Nat.ble (depth (dual f)) i) (restr (newP N rs i) (tree N rs dc i (dual f))) (cmpT N rs i (tree N rs dc i) (dual f)) =
      bsel (Nat.ble (depth f) i) (restr (newP N rs i) (tree N rs dc i f)) (cmpT N rs i (tree N rs dc i) f)
    rw [depth_dual f, tree_dual N rs dc i f, cmpT_dual N rs i (tree N rs dc i) f]

theorem tv_dual (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (D : Nat) (f : Fm)
    (s : List (Nat × Nat)) : Tv N rs dc D (dual f) s = ((s, !(pol f)) ∈ brs (tree N rs dc D f)) := by
  show ((s, pol (dual f)) ∈ brs (tree N rs dc D (dual f))) = ((s, !(pol f)) ∈ brs (tree N rs dc D f))
  rw [pol_dual f, tree_dual N rs dc D f]

end Found.Pnp161

#print axioms Found.Pnp161.depth_dual
#print axioms Found.Pnp161.depthL_dual
#print axioms Found.Pnp161.pol_dual
#print axioms Found.Pnp161.cmpT_dual
#print axioms Found.Pnp161.tree_dual
#print axioms Found.Pnp161.tv_dual
