/-
  T330 piece 782. found/Pnp782 -- the collapse of the second level for any class (route (a)-2,
  step (ix-2): Santhanam's Lemma 2.3 with the class as a parameter, for the register machine and
  for the indexed model alike).

  Let D be a class of languages closed under pointwise equality and complement. N D is the class
  of languages x |-> exists w with |w| <= a |x| + c and V (enc x w), V in D; Pi2 D and Sig2 D are the
  two second levels with linear bounds and a D predicate. If N D is inside D, both second levels are
  inside D (gpi2_collapse, gsig2_collapse); the proofs are those of Pnp768 with D abstract, so
  Pnp768 is the case D = DLIN_RM.
    * NC, Pi2C, Sig2C; gpi2_collapse, gsig2_collapse.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp768

namespace Found.Pnp782

open Found.Pnp4 (enc)
open Found.Pnp76 (upTo)
open Found.Pnp761 (bool_eq_of_iff)
open Found.Pnp768 (srch_iff)

section
variable (D : (List Bool -> Bool) -> Prop)

def NC (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => D V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= a * x.length + c /\ V (enc x w) = true

def Pi2C (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => Exists fun a' : Nat =>
    Exists fun c' : Nat => D V /\ forall x, L x = true <->
      forall y : List Bool, y.length <= a * x.length + c ->
        Exists fun z : List Bool => z.length <= a' * (enc x y).length + c' /\ V (enc (enc x y) z) = true

def Sig2C (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun a : Nat => Exists fun c : Nat => Exists fun a' : Nat =>
    Exists fun c' : Nat => D V /\ forall x, L x = true <->
      Exists fun y : List Bool => y.length <= a * x.length + c /\
        forall z : List Bool, z.length <= a' * (enc x y).length + c' -> V (enc (enc x y) z) = true

end

theorem gpi2_collapse (D : (List Bool -> Bool) -> Prop)
    (congr : forall L L', D L -> (forall x, L x = L' x) -> D L')
    (compl : forall L, D L -> D (fun x => !(L x)))
    (h : forall L, NC D L -> D L) (L : List Bool -> Bool) (hs : Pi2C D L) : D L := by
  obtain ⟨V, a, c, a', c', hV, hL⟩ := hs
  let Q : List Bool -> Bool := fun u => upTo (fun z => V (enc u z)) (a' * u.length + c')
  have hQ : D Q := h Q ⟨V, a', c', hV, fun u => srch_iff _ _⟩
  let M : List Bool -> Bool := fun x => upTo (fun y => !(Q (enc x y))) (a * x.length + c)
  have hM : D M := h M ⟨fun w => !(Q w), a, c, compl Q hQ, fun x => srch_iff _ _⟩
  refine congr _ _ (compl M hM) (fun x => bool_eq_of_iff _ _ (Iff.intro (fun hx => ?_) (fun hx => ?_)))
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

theorem gsig2_collapse (D : (List Bool -> Bool) -> Prop)
    (congr : forall L L', D L -> (forall x, L x = L' x) -> D L')
    (compl : forall L, D L -> D (fun x => !(L x)))
    (h : forall L, NC D L -> D L) (L : List Bool -> Bool) (hs : Sig2C D L) : D L := by
  obtain ⟨V, a, c, a', c', hV, hL⟩ := hs
  let Q : List Bool -> Bool := fun u => upTo (fun z => !(V (enc u z))) (a' * u.length + c')
  have hQ : D Q := h Q ⟨fun w => !(V w), a', c', compl V hV, fun u => srch_iff _ _⟩
  let M : List Bool -> Bool := fun x => upTo (fun y => !(Q (enc x y))) (a * x.length + c)
  have hM : D M := h M ⟨fun w => !(Q w), a, c, compl Q hQ, fun x => srch_iff _ _⟩
  refine congr _ _ hM (fun x => bool_eq_of_iff _ _ (Iff.intro (fun hx => ?_) (fun hx => ?_)))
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

end Found.Pnp782

#print axioms Found.Pnp782.gpi2_collapse
#print axioms Found.Pnp782.gsig2_collapse
