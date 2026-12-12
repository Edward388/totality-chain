/-
  T330 piece 767. found/Pnp767 -- linear-time classes of the register machine (route (a)-2, step
  (viii): the classes of the PPST/Santhanam argument at linear scale).

  DLIN_RM: decided by a register program within a linear number of steps (Pnp764.SLin).
  NLIN_RM: x is in L iff some witness of linear length makes a DLIN_RM predicate accept enc x w.
  DLIN_RM is closed under pointwise equality (dlin_congr) and under complement (dlin_compl, by
  Pnp765.dec_compl); so if NLIN_RM is inside DLIN_RM, the complement of every NLIN_RM language is
  in DLIN_RM (conlin_dlin), the first step of the linear collapse (Santhanam, Lemma 2.3).
    * InDLIN, InNLIN; dlin_congr, dlin_compl, conlin_dlin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp765

namespace Found.Pnp767

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM)
open Found.Pnp764 (SLin)

def InDLIN (L : List Bool -> Bool) : Prop :=
  Exists fun D => Exists fun e : PE => SLin e /\ DecRM D e L

def InNLIN (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => InDLIN V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= a * x.length + c /\ V (enc x w) = true

theorem dlin_congr (L L' : List Bool -> Bool) (h : InDLIN L) (he : forall x, L x = L' x) : InDLIN L' :=
  match h with
  | ⟨D, e, hl, hD⟩ => ⟨D, e, hl, fun x => match hD x with
    | ⟨N, y, h1, h2, h3, h4⟩ => ⟨N, y, h1, h2, h3, h4.trans (he x)⟩⟩

theorem dlin_compl (L : List Bool -> Bool) (h : InDLIN L) : InDLIN (fun x => !(L x)) :=
  match h with
  | ⟨D, e, hl, hD⟩ => ⟨_, _, Found.Pnp765.slin_compl e hl, Found.Pnp765.dec_compl D e L hD⟩

/-- If NLIN_RM is inside DLIN_RM, so is coNLIN_RM. -/
theorem conlin_dlin (h : forall L, InNLIN L -> InDLIN L) (L : List Bool -> Bool)
    (hc : InNLIN (fun x => !(L x))) : InDLIN L :=
  dlin_congr _ _ (dlin_compl _ (h _ hc)) (fun x => by
    show (!(!(L x))) = L x
    cases L x with
    | true => rfl
    | false => rfl)

end Found.Pnp767

#print axioms Found.Pnp767.dlin_congr
#print axioms Found.Pnp767.dlin_compl
#print axioms Found.Pnp767.conlin_dlin
