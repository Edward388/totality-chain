/-
  T330 piece 342. found/Pnp342 -- the canonical tree queries only free variables (route W,
  algorithmic side: fifth piece toward satisfiability of bounded-depth circuits; in the switching
  lemma the variables of a long path are stars of the restriction).

  A tree is free for rho when every variable on every path of it is left unassigned by rho (FreeT).
  Freeness passes to every rho' whose free variables include those of rho (freeT_mono). The query
  tree of a list is free for rho when its continuations are free for every extension (qry_free),
  hence the canonical tree of a DNF under rho is free for rho (ct_free).
    * FreeT, Sub;
    * freeT_leaf, freeT_mono, sub_upd, sub_trans, qry_free, ct_free.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp341

namespace Found.Pnp342

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT qry vs ct falsT)
open Found.Pnp341 (Follows)
open Found.Pnp115 (mem_cons_cases)

/-- Every variable on every path of T is left free by rho. -/
def FreeT (rho : Nat -> Option Bool) (T : DT) : Prop :=
  forall (p : List (Nat × Bool)) (T' : DT), Follows p T T' -> forall x, x ∈ p -> rho x.1 = none

/-- The free variables of r are free in rho. -/
def Sub (r rho : Nat -> Option Bool) : Prop := forall w, r w = none -> rho w = none

theorem freeT_leaf (rho : Nat -> Option Bool) (b : Bool) : FreeT rho (.leaf b)
  | [], _, _, _, hx => by cases hx
  | _ :: _, _, hf, _, _ => False.elim hf

theorem freeT_mono (r rho : Nat -> Option Bool) (hs : Sub r rho) (T : DT) (h : FreeT r T) :
    FreeT rho T :=
  fun p T' hf x hx => hs x.1 (h p T' hf x hx)

theorem sub_upd (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : Sub (upd rho v b) rho := by
  intro w hw
  cases e : Nat.beq w v with
  | true => rw [beq_eq w v e, upd_same rho v b] at hw; cases hw
  | false => rw [upd_other rho v w b e] at hw; exact hw

theorem sub_trans (a b c : Nat -> Option Bool) (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  fun w hw => h2 w (h1 w hw)

/-- The query tree is free for rho when the continuations are free for every r with Sub r rho. -/
theorem qry_free (k : (Nat -> Option Bool) -> DT) :
    forall (l : List Nat) (rho : Nat -> Option Bool),
      (forall r, Sub r rho -> FreeT r (k r)) -> FreeT rho (qry k l rho)
  | [], rho, hk => hk rho (fun _ h => h)
  | v :: l, rho, hk => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e]
    cases hv : rho v with
    | some _ => exact qry_free k l rho hk
    | none =>
      have sub_b : forall b : Bool, FreeT rho (qry k l (upd rho v b)) := fun b =>
        freeT_mono (upd rho v b) rho (sub_upd rho v b) _
          (qry_free k l (upd rho v b) (fun r hr => hk r (sub_trans r _ rho hr (sub_upd rho v b))))
      intro p T' hf x hx
      cases p with
      | nil => cases hx
      | cons y p =>
        obtain ⟨w, b⟩ := y
        obtain ⟨ew, hf'⟩ := hf
        cases mem_cons_cases hx with
        | inl ex => rw [ex]; show rho w = none; rw [ew]; exact hv
        | inr hx' =>
          cases b with
          | true => exact sub_b true p T' hf' x hx'
          | false => exact sub_b false p T' hf' x hx'

/-- The canonical tree of a DNF under rho queries only variables left free by rho. -/
theorem ct_free : forall (D : DNF) (rho : Nat -> Option Bool), FreeT rho (ct D rho)
  | [], rho => freeT_leaf rho false
  | t :: D, rho => by
    have e : ct (t :: D) rho = (match falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e]
    cases falsT rho t with
    | true => exact ct_free D rho
    | false =>
      refine qry_free _ (vs t) rho (fun r _ => ?_)
      show FreeT r (match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
        | true => .leaf true
        | false => ct D r)
      cases Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
      | true => exact freeT_leaf r true
      | false => exact ct_free D r

end Found.Pnp342

#print axioms Found.Pnp342.FreeT
#print axioms Found.Pnp342.Sub
#print axioms Found.Pnp342.freeT_leaf
#print axioms Found.Pnp342.freeT_mono
#print axioms Found.Pnp342.sub_upd
#print axioms Found.Pnp342.sub_trans
#print axioms Found.Pnp342.qry_free
#print axioms Found.Pnp342.ct_free
