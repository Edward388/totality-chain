/-
  T330 piece 657. found/Pnp657 -- the leaf counts without subtraction (route W, algorithmic side:
  the DNF leaves of the bottom count split into a positive and a negative tree run).

  Tree values add in the leaf values (tv_add). The bottom count cntN n R splits as cntP - cntQ
  with cntQ <= cntP: cntP counts R ++ C at a CNF leaf and R at a DNF leaf, cntQ counts R ++ negD D
  at a DNF leaf (cntN_split, cntQ_le). So for any tree whose leaf values are cntN on such leaves (on a set of nodes closed under children),
  the tree value is the positive run minus the negative run (tv_split), with no subtraction
  inside the tree.
    * cntP, cntQ;
    * e4, tvL_add, tv_add, cntN_split, cntQ_le, tv_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp656
import found.Pnp522
import lib.Semi

namespace Found.Pnp657

open Found.RootComp (CNF)
open Found.Pnp328 (VB)
open Found.Pnp335 (cmp count PF)
open Found.Pnp337 (DNF PD negD)
open Found.Pnp383 (LC)
open Found.Pnp520 (cmp_split add_sub')
open Found.Pnp521 (nrmF)
open Found.Pnp522 (cntN cnt_nrm vb_app vb_negD)
open Found.Pnp635 (tvL tv)

theorem e4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by lib_nat

theorem tvL_add {α : Type} (c1 c2 : α -> Nat) : forall l : List α,
    tvL (fun y => c1 y + c2 y) l = tvL c1 l + tvL c2 l
  | [] => rfl
  | y :: ys => by
    show c1 y + c2 y + tvL (fun y => c1 y + c2 y) ys = c1 y + tvL c1 ys + (c2 y + tvL c2 ys)
    rw [tvL_add c1 c2 ys, e4]

theorem tv_add {α : Type} (lf : α -> Bool) (kids : α -> List α) (p q d : α -> Nat) (P : α -> Prop)
    (hP : forall x, P x -> lf x = false -> Found.Pnp636.AllL P (kids x))
    (h : forall x, P x -> lf x = true -> p x = d x + q x) :
    forall (m : Nat) (x : α), P x -> tv lf p kids m x = tv lf d kids m x + tv lf q kids m x
  | 0, _, _ => rfl
  | m + 1, x, px => by
    show (match lf x with | true => p x | false => tvL (tv lf p kids m) (kids x)) =
      (match lf x with | true => d x | false => tvL (tv lf d kids m) (kids x)) +
      (match lf x with | true => q x | false => tvL (tv lf q kids m) (kids x))
    cases e : lf x with
    | true => exact h x px e
    | false =>
      show tvL (tv lf p kids m) (kids x) = tvL (tv lf d kids m) (kids x) + tvL (tv lf q kids m) (kids x)
      rw [<- tvL_add]
      exact Found.Pnp636.tvL_congr _ _ (kids x) (Found.Pnp636.allL_mono _ _ (fun y hy => tv_add lf kids p q d P hP h m y hy) (kids x)
        (hP x px e))

/-- The positive part of the bottom count. -/
def cntP (n : Nat) (R : CNF) : LC -> Nat
  | .cnf C => count (nrmF (R ++ C)) n (n + 1) (fun _ => none)
  | .dnf _ => count (nrmF R) n (n + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

/-- The negative part of the bottom count. -/
def cntQ (n : Nat) (R : CNF) : LC -> Nat
  | .cnf _ => 0
  | .dnf D => count (nrmF (R ++ negD D)) n (n + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

/-- Under the variable bounds of a DNF leaf, the negative part is at most the positive part. -/
theorem cntQ_le (n : Nat) (R : CNF) (D : DNF) (hR : forall c, c ∈ R -> VB n c) (hD : forall t, t ∈ D -> VB n t) :
    cntQ n R (.dnf D) <= cntP n R (.dnf D) := by
  show count (nrmF (R ++ negD D)) n (n + 1) (fun _ => none) <= count (nrmF R) n (n + 1) (fun _ => none)
  rw [cnt_nrm n R hR, cnt_nrm n (R ++ negD D) (vb_app n R (negD D) hR (vb_negD n D hD))]
  have hs := cmp_split (PF R) (PD D) n (fun _ => none)
  have e2 : cmp (PF (R ++ negD D)) n (fun _ => none) = cmp (fun a => PF R a && !PD D a) n (fun _ => none) :=
    Found.Pnp520.cmp_ext _ _ (fun a => by
      show Found.RootComp.evalCNF a (R ++ negD D) = (Found.RootComp.evalCNF a R && !Found.Pnp337.evalDNF a D)
      rw [Found.Pnp520.evalCNF_app, Found.Pnp337.cnf_negD]) n _
  rw [e2, <- hs]
  exact Nat.le_add_left _ _

/-- The bottom count is the positive part minus the negative part, when that is at most it. -/
theorem cntN_split (n : Nat) (R : CNF) (f : LC) (h : cntQ n R f <= cntP n R f) :
    cntP n R f = cntN n R f + cntQ n R f := by
  have ⟨j, e⟩ := Found.Pnp636.le_ex h
  cases f with
  | cnf C => rfl
  | dnf D =>
    show cntP n R (.dnf D) = cntP n R (.dnf D) - cntQ n R (.dnf D) + cntQ n R (.dnf D)
    rw [e, Nat.add_comm (cntQ n R (.dnf D)) j, add_sub']
  | orL _ => rfl
  | andL _ => rfl

/-- Tree values with the bottom count: the positive run minus the negative run. -/
theorem tv_split {α : Type} (lf : α -> Bool) (kids : α -> List α) (nl : α -> Nat) (fl : α -> LC) (R : CNF)
    (P : α -> Prop) (hP : forall x, P x -> lf x = false -> Found.Pnp636.AllL P (kids x))
    (h : forall x, P x -> lf x = true -> cntQ (nl x) R (fl x) <= cntP (nl x) R (fl x)) (m : Nat) (x : α) (px : P x) :
    tv lf (fun y => cntP (nl y) R (fl y)) kids m x =
      tv lf (fun y => cntN (nl y) R (fl y)) kids m x + tv lf (fun y => cntQ (nl y) R (fl y)) kids m x :=
  tv_add lf kids _ _ _ P hP (fun y py hy => cntN_split (nl y) R (fl y) (h y py hy)) m x px

end Found.Pnp657

#print axioms Found.Pnp657.e4
#print axioms Found.Pnp657.tvL_add
#print axioms Found.Pnp657.tv_add
#print axioms Found.Pnp657.cntQ_le
#print axioms Found.Pnp657.cntN_split
#print axioms Found.Pnp657.tv_split
