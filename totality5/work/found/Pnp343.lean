/-
  T330 piece 343. found/Pnp343 -- the variables on a path of the canonical tree are free and
  pairwise distinct (route W, algorithmic side: sixth piece toward satisfiability of
  bounded-depth circuits; the long path of the switching lemma fixes s distinct stars).

  NF rho p: the first variable of p is free in rho and the rest is NF for rho extended by the first
  answer. NF gives freeness in rho (nf_free) and distinctness (nf_head: no later pair repeats the
  first variable). NF passes to every rho' with fewer assigned variables (nf_mono). A tree is
  NF-good for rho when every path of it is NF (Good); query trees and the canonical tree of a DNF
  are good (qry_good, ct_good).
    * NF, Good;
    * sub_upd2, nf_mono, nf_free, nf_head, good_leaf, good_mono, qry_good, ct_good.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp342

namespace Found.Pnp343

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT qry vs ct falsT)
open Found.Pnp341 (Follows)
open Found.Pnp342 (Sub sub_upd sub_trans)
open Found.Pnp115 (mem_cons_cases)

/-- Along p every queried variable is free when it is queried. -/
def NF : (Nat -> Option Bool) -> List (Nat × Bool) -> Prop
  | _, [] => True
  | rho, (v, b) :: p => rho v = none /\ NF (upd rho v b) p

/-- Every path of T is NF for rho. -/
def Good (rho : Nat -> Option Bool) (T : DT) : Prop :=
  forall (p : List (Nat × Bool)) (T' : DT), Follows p T T' -> NF rho p

theorem sub_upd2 (r rho : Nat -> Option Bool) (v : Nat) (b : Bool) (h : Sub r rho) :
    Sub (upd r v b) (upd rho v b) := by
  intro w hw
  cases e : Nat.beq w v with
  | true => rw [beq_eq w v e, upd_same r v b] at hw; cases hw
  | false => rw [upd_other r v w b e] at hw; rw [upd_other rho v w b e]; exact h w hw

theorem nf_mono : forall (p : List (Nat × Bool)) (r rho : Nat -> Option Bool), Sub r rho ->
    NF r p -> NF rho p
  | [], _, _, _, _ => True.intro
  | (v, b) :: p, r, rho, hs, ⟨h1, h2⟩ =>
    ⟨hs v h1, nf_mono p (upd r v b) (upd rho v b) (sub_upd2 r rho v b hs) h2⟩

theorem nf_free : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool), NF rho p ->
    forall x, x ∈ p -> rho x.1 = none
  | [], _, _, _, hx => by cases hx
  | (v, b) :: p, rho, ⟨h1, h2⟩, x, hx => by
    cases mem_cons_cases hx with
    | inl ex => rw [ex]; exact h1
    | inr hx' => exact sub_upd rho v b x.1 (nf_free p (upd rho v b) h2 x hx')

/-- No later pair of an NF path repeats its first variable. -/
theorem nf_head (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (p : List (Nat × Bool))
    (h : NF rho ((v, b) :: p)) : forall x, x ∈ p -> x.1 = v -> False := by
  intro x hx ex
  have hf := nf_free p (upd rho v b) h.2 x hx
  rw [ex, upd_same rho v b] at hf
  cases hf

theorem good_leaf (rho : Nat -> Option Bool) (c : Bool) : Good rho (.leaf c)
  | [], _, _ => True.intro
  | _ :: _, _, hf => False.elim hf

theorem good_mono (r rho : Nat -> Option Bool) (hs : Sub r rho) (T : DT) (h : Good r T) :
    Good rho T :=
  fun p T' hf => nf_mono p r rho hs (h p T' hf)

theorem qry_good (k : (Nat -> Option Bool) -> DT) :
    forall (l : List Nat) (rho : Nat -> Option Bool),
      (forall r, Sub r rho -> Good r (k r)) -> Good rho (qry k l rho)
  | [], rho, hk => hk rho (fun _ h => h)
  | v :: l, rho, hk => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e]
    cases hv : rho v with
    | some _ => exact qry_good k l rho hk
    | none =>
      have sub_b : forall b : Bool, Good (upd rho v b) (qry k l (upd rho v b)) := fun b =>
        qry_good k l (upd rho v b) (fun r hr => hk r (sub_trans r _ rho hr (sub_upd rho v b)))
      intro p T' hf
      cases p with
      | nil => exact True.intro
      | cons y p =>
        obtain ⟨w, b⟩ := y
        obtain ⟨ew, hf'⟩ := hf
        rw [ew]
        refine ⟨hv, ?_⟩
        cases b with
        | true => exact sub_b true p T' hf'
        | false => exact sub_b false p T' hf'

/-- Every path of the canonical tree of a DNF under rho is NF for rho: its variables are free
    in rho and pairwise distinct. -/
theorem ct_good : forall (D : DNF) (rho : Nat -> Option Bool), Good rho (ct D rho)
  | [], rho => good_leaf rho false
  | t :: D, rho => by
    have e : ct (t :: D) rho = (match falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e]
    cases falsT rho t with
    | true => exact ct_good D rho
    | false =>
      refine qry_good _ (vs t) rho (fun r _ => ?_)
      show Good r (match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
        | true => .leaf true
        | false => ct D r)
      cases Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
      | true => exact good_leaf r true
      | false => exact ct_good D r

end Found.Pnp343

#print axioms Found.Pnp343.NF
#print axioms Found.Pnp343.Good
#print axioms Found.Pnp343.sub_upd2
#print axioms Found.Pnp343.nf_mono
#print axioms Found.Pnp343.nf_free
#print axioms Found.Pnp343.nf_head
#print axioms Found.Pnp343.good_leaf
#print axioms Found.Pnp343.good_mono
#print axioms Found.Pnp343.qry_good
#print axioms Found.Pnp343.ct_good
