/-
  T330 piece 768. found/Pnp768 -- the linear collapse of the second level (route (a)-2, step
  (viii): Santhanam, Lemma 2.3, at linear scale on the register machine).

  InPi2LIN L: x is in L iff every y with |y| <= a |x| + c has some z with |z| <= a' |enc x y| + c'
  accepted by a DLIN_RM predicate on enc (enc x y) z. If NLIN_RM is inside DLIN_RM, the inner
  existential (a bounded search, Pnp76.upTo) is an NLIN_RM language of u = enc x y, hence in
  DLIN_RM; its complement is in DLIN_RM (Pnp767.dlin_compl), so the complement of L is an NLIN_RM
  language, hence in DLIN_RM, and L is in DLIN_RM (pi2_collapse). InSig2LIN collapses the same way
  (sig2lin_collapse). All bounds stay linear because only complement (three steps) and the
  hypothesis are used, never a composition of programs.
    * InPi2LIN, InSig2LIN; srch_iff, not_true, pi2_collapse, sig2lin_collapse.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp767
import found.Pnp761

namespace Found.Pnp768

open Found.Pnp4 (enc)
open Found.Pnp76 (upTo upTo_true upTo_of)
open Found.Pnp761 (bool_eq_of_iff)
open Found.Pnp767 (InDLIN InNLIN dlin_congr dlin_compl)

def InPi2LIN (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => Exists fun a' : Nat =>
    Exists fun c' : Nat => InDLIN V /\ forall x, L x = true <->
      forall y : List Bool, y.length <= a * x.length + c ->
        Exists fun z : List Bool => z.length <= a' * (enc x y).length + c' /\ V (enc (enc x y) z) = true

def InSig2LIN (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => Exists fun a' : Nat =>
    Exists fun c' : Nat => InDLIN V /\ forall x, L x = true <->
      Exists fun y : List Bool => y.length <= a * x.length + c /\
        forall z : List Bool, z.length <= a' * (enc x y).length + c' -> V (enc (enc x y) z) = true

theorem srch_iff (g : List Bool -> Bool) (B : Nat) :
    upTo g B = true <-> Exists fun w : List Bool => w.length <= B /\ g w = true :=
  Iff.intro (fun h => upTo_true g B h) (fun h => match h with | ⟨w, hw, hg⟩ => upTo_of g w hg B hw)

theorem not_true (b : Bool) (h : Not (b = true)) : b = false := by
  cases b with
  | true => exact absurd rfl h
  | false => rfl

/-- If NLIN_RM is inside DLIN_RM, so is the linear second level (universal-existential). -/
theorem pi2_collapse (h : forall L, InNLIN L -> InDLIN L) (L : List Bool -> Bool) (hs : InPi2LIN L) : InDLIN L := by
  obtain ⟨V, a, c, a', c', hV, hL⟩ := hs
  let Q : List Bool -> Bool := fun u => upTo (fun z => V (enc u z)) (a' * u.length + c')
  have hQ : InDLIN Q := h Q ⟨V, a', c', hV, fun u => srch_iff _ _⟩
  let M : List Bool -> Bool := fun x => upTo (fun y => !(Q (enc x y))) (a * x.length + c)
  have hM : InDLIN M := h M ⟨fun w => !(Q w), a, c, dlin_compl Q hQ, fun x => srch_iff _ _⟩
  refine dlin_congr _ _ (dlin_compl M hM) (fun x => bool_eq_of_iff _ _ (Iff.intro (fun hx => ?_) (fun hx => ?_)))
  · refine (hL x).2 (fun y hy => (srch_iff _ _).1 ?_)
    cases e : Q (enc x y) with
    | true => exact e
    | false =>
      have hm : M x = true := (srch_iff _ _).2 ⟨y, hy, by show (!(Q (enc x y))) = true; rw [e]; rfl⟩
      have hx' : (!(M x)) = true := hx
      rw [hm] at hx'
      exact Bool.noConfusion hx'
  · show (!(M x)) = true
    cases e : M x with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hq⟩ := (srch_iff _ _).1 e
      have hq' : Q (enc x y) = true := (srch_iff _ _).2 ((hL x).1 hx y hy)
      have hq'' : (!(Q (enc x y))) = true := hq
      rw [hq'] at hq''
      exact Bool.noConfusion hq''

/-- The existential-universal linear second level collapses the same way. -/
theorem sig2lin_collapse (h : forall L, InNLIN L -> InDLIN L) (L : List Bool -> Bool) (hs : InSig2LIN L) :
    InDLIN L := by
  obtain ⟨V, a, c, a', c', hV, hL⟩ := hs
  let Q : List Bool -> Bool := fun u => upTo (fun z => !(V (enc u z))) (a' * u.length + c')
  have hQ : InDLIN Q := h Q ⟨fun w => !(V w), a', c', dlin_compl V hV, fun u => srch_iff _ _⟩
  let M : List Bool -> Bool := fun x => upTo (fun y => !(Q (enc x y))) (a * x.length + c)
  have hM : InDLIN M := h M ⟨fun w => !(Q w), a, c, dlin_compl Q hQ, fun x => srch_iff _ _⟩
  refine dlin_congr _ _ hM (fun x => bool_eq_of_iff _ _ (Iff.intro (fun hx => ?_) (fun hx => ?_)))
  · obtain ⟨y, hy, hq⟩ := (srch_iff _ _).1 hx
    refine (hL x).2 ⟨y, hy, fun z hz => ?_⟩
    cases e : V (enc (enc x y) z) with
    | true => rfl
    | false =>
      have hq1 : Q (enc x y) = true := (srch_iff _ _).2 ⟨z, hz, by show (!(V (enc (enc x y) z))) = true; rw [e]; rfl⟩
      have hq2 : (!(Q (enc x y))) = true := hq
      rw [hq1] at hq2
      exact Bool.noConfusion hq2
  · obtain ⟨y, hy, hall⟩ := (hL x).1 hx
    refine (srch_iff _ _).2 ⟨y, hy, ?_⟩
    show (!(Q (enc x y))) = true
    cases e : Q (enc x y) with
    | false => rfl
    | true =>
      obtain ⟨z, hz, hv⟩ := (srch_iff _ _).1 e
      have hv' : (!(V (enc (enc x y) z))) = true := hv
      rw [hall z hz] at hv'
      exact Bool.noConfusion hv'

end Found.Pnp768

#print axioms Found.Pnp768.srch_iff
#print axioms Found.Pnp768.not_true
#print axioms Found.Pnp768.pi2_collapse
#print axioms Found.Pnp768.sig2lin_collapse
