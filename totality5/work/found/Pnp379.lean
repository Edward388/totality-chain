/-
  T330 piece 379. found/Pnp379 -- a restriction applied to an unbounded fan-in formula (route W,
  algorithmic side: forty-second piece toward satisfiability of bounded-depth circuits).

  rst rho f replaces every literal on a fixed variable by a constant (andL [] for true, orL [] for
  false) and keeps the rest. On every assignment consistent with rho it has the value of f
  (ev_rst), and its depth is at most depth f + 1 (depth_rst: a literal may become a constant gate). The
  formulas are those of Pnp132 (Fm, ev, depth).
    * cst, rstLit, rst, rstL;
    * ev_cst, ev_rstLit, ev_rst, depth_cst, max_le', le_max_l, le_max_r, max_mono, max_succ, depth_rst.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp378

namespace Found.Pnp379

open Found.Pnp329 (Cons)
open Found.Pnp132 (Fm ev evOr evAnd litv depth depthL)

/-- The constant formula with value b. -/
def cst : Bool -> Fm
  | true => .andL []
  | false => .orL []

def rstLitAux (v : Nat) (b : Bool) : Option Bool -> Fm
  | none => .lit v b
  | some c => cst (litv (fun _ => c) v b)

def rstLit (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : Fm := rstLitAux v b (rho v)

mutual
def rst (rho : Nat -> Option Bool) : Fm -> Fm
  | .lit v b => rstLit rho v b
  | .orL l => .orL (rstL rho l)
  | .andL l => .andL (rstL rho l)
def rstL (rho : Nat -> Option Bool) : List Fm -> List Fm
  | [] => []
  | f :: l => rst rho f :: rstL rho l
end

theorem ev_cst (a : Nat -> Bool) : forall b : Bool, ev a (cst b) = b
  | true => rfl
  | false => rfl

theorem ev_rstLit (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) (v : Nat) (b : Bool) :
    ev a (rstLit rho v b) = litv a v b := by
  unfold rstLit
  cases e : rho v with
  | none => rfl
  | some c =>
    show ev a (cst (litv (fun _ => c) v b)) = litv a v b
    rw [ev_cst]
    have hv : a v = c := hc v c e
    cases b with
    | true => exact hv.symm
    | false => show (!c) = !(a v); rw [hv]

mutual
theorem ev_rst (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall f : Fm, ev a (rst rho f) = ev a f
  | .lit v b => ev_rstLit a rho hc v b
  | .orL l => evOr_rst a rho hc l
  | .andL l => evAnd_rst a rho hc l
theorem evOr_rst (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : List Fm, evOr a (rstL rho l) = evOr a l
  | [] => rfl
  | f :: l => by
    show (ev a (rst rho f) || evOr a (rstL rho l)) = (ev a f || evOr a l)
    rw [ev_rst a rho hc f, evOr_rst a rho hc l]
theorem evAnd_rst (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : List Fm, evAnd a (rstL rho l) = evAnd a l
  | [] => rfl
  | f :: l => by
    show (ev a (rst rho f) && evAnd a (rstL rho l)) = (ev a f && evAnd a l)
    rw [ev_rst a rho hc f, evAnd_rst a rho hc l]
end

theorem depth_cst : forall b : Bool, depth (cst b) = 1
  | true => rfl
  | false => rfl

theorem max_le' (a b c : Nat) (h1 : a <= c) (h2 : b <= c) : Nat.max a b <= c := by
  show @ite Nat (a <= b) (Nat.decLe a b) b a <= c
  cases Nat.decLe a b with
  | isTrue _ => exact h2
  | isFalse _ => exact h1

theorem le_max_l (a b : Nat) : a <= Nat.max a b := by
  show a <= @ite Nat (a <= b) (Nat.decLe a b) b a
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl a

theorem le_max_r (a b : Nat) : b <= Nat.max a b := by
  show b <= @ite Nat (a <= b) (Nat.decLe a b) b a
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse h =>
    cases Nat.lt_or_ge b a with
    | inl hl => exact Nat.le_of_lt hl
    | inr hg => exact absurd hg h

theorem max_mono (a b c d : Nat) (h1 : a <= c) (h2 : b <= d) : Nat.max a b <= Nat.max c d :=
  max_le' a b _ (Nat.le_trans h1 (le_max_l c d)) (Nat.le_trans h2 (le_max_r c d))

theorem max_succ (a b : Nat) : Nat.max (a + 1) (b + 1) <= Nat.max a b + 1 :=
  max_le' _ _ _ (Nat.succ_le_succ (le_max_l a b)) (Nat.succ_le_succ (le_max_r a b))

mutual
/-- Restriction raises the depth by at most one (a literal may become a constant gate). -/
theorem depth_rst (rho : Nat -> Option Bool) : forall f : Fm, depth (rst rho f) <= depth f + 1
  | .lit v b => by
    show depth (rstLitAux v b (rho v)) <= 0 + 1
    cases rho v with
    | none => exact Nat.zero_le _
    | some c =>
      show depth (cst (litv (fun _ => c) v b)) <= 0 + 1
      rw [depth_cst]; exact Nat.le_refl 1
  | .orL l => by
    show depthL (rstL rho l) + 1 <= depthL l + 1 + 1
    exact Nat.succ_le_succ (depthL_rst rho l)
  | .andL l => by
    show depthL (rstL rho l) + 1 <= depthL l + 1 + 1
    exact Nat.succ_le_succ (depthL_rst rho l)
theorem depthL_rst (rho : Nat -> Option Bool) : forall l : List Fm, depthL (rstL rho l) <= depthL l + 1
  | [] => Nat.zero_le _
  | f :: l => by
    show Nat.max (depth (rst rho f)) (depthL (rstL rho l)) <= Nat.max (depth f) (depthL l) + 1
    exact Nat.le_trans (max_mono _ _ _ _ (depth_rst rho f) (depthL_rst rho l)) (max_succ _ _)
end

end Found.Pnp379

#print axioms Found.Pnp379.ev_cst
#print axioms Found.Pnp379.ev_rstLit
#print axioms Found.Pnp379.ev_rst
#print axioms Found.Pnp379.depth_cst
#print axioms Found.Pnp379.max_le'
#print axioms Found.Pnp379.le_max_l
#print axioms Found.Pnp379.le_max_r
#print axioms Found.Pnp379.max_mono
#print axioms Found.Pnp379.max_succ
#print axioms Found.Pnp379.depth_rst
#print axioms Found.Pnp379.evOr_rst
#print axioms Found.Pnp379.evAnd_rst
#print axioms Found.Pnp379.depthL_rst
