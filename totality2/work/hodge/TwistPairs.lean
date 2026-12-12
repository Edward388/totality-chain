/-
  hodge/TwistPairs.lean — T41 cycle 1446 (goal G832 — done): being a union of complementary pairs is a property of
  the Galois orbit. For m = m' + 2, a unit t and entries in (0, m):
    twist_inj      ⟨tx⟩ = ⟨ty⟩, x, y < m ⇒ x = y   (UnitInv.inverse)
    contains_map   f injective on P ⇒ (map f l).contains (f a) = l.contains a
    erase_map      f injective on P ⇒ (map f l).erase (f a) = map f (l.erase a)
    twist_pairs    allPairs m k c ⇒ allPairs m k (t·c)
  (the partner m − ⟨tx⟩ of ⟨tx⟩ is ⟨t(m − x)⟩ by PairTwist.twist_pair). So a three-pairs certificate for one
  representative covers the whole Galois orbit.

  Lean 4 core plus hodge/UnitInv, hodge/PairTwist, hodge/TwistHalf (mul_red), hodge/ComplInv (compl_inR),
  hodge/GaloisOrbit (twist, mul_mod).
-/
import hodge.UnitInv
import hodge.PairTwist
import hodge.TwistHalf
import hodge.ComplInv

namespace TwistPairs
open PairsSplit

theorem twist_inj (m' t x y : Nat) (hg : Nat.gcd t (m' + 1 + 1) = 1) (hx : x < m' + 1 + 1) (hy : y < m' + 1 + 1)
    (h : (t * x) % (m' + 1 + 1) = (t * y) % (m' + 1 + 1)) : x = y := by
  have ⟨v, hv⟩ := UnitInv.inverse t m' hg
  have a := GaloisOrbit.mul_mod (m' + 1) v t x
  have b := GaloisOrbit.mul_mod (m' + 1) v t y
  rw [h, b, ← TwistHalf.mul_red (m' + 1) (v * t) x, ← TwistHalf.mul_red (m' + 1) (v * t) y, hv,
    Nat.one_mul, Nat.one_mul, ModHand.mod_lt' x _ hx, ModHand.mod_lt' y _ hy] at a
  exact a.symm

theorem contains_map (P : Nat → Bool) (f : Nat → Nat) (hinj : ∀ a b, P a = true → P b = true → f a = f b → a = b)
    (a : Nat) (ha : P a = true) : ∀ l : List Nat, l.all P = true → (l.map f).contains (f a) = l.contains a
  | [], _ => rfl
  | b :: l, hl => by
    have hl' : (P b && l.all P) = true := hl
    show (match f a == f b with | true => true | false => (l.map f).contains (f a))
      = (match a == b with | true => true | false => l.contains a)
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [e, show (f b == f b) = true from FamBal.beq_refl' (f b)]
    | false =>
      have hf : (f a == f b) = false := by
        cases e : (f a == f b) with
        | false => rfl
        | true =>
          have eab := hinj a b ha (andL hl') (Nat.eq_of_beq_eq_true e)
          rw [eab, show (b == b) = true from FamBal.beq_refl' b] at hab
          exact Bool.noConfusion hab
      rw [hf]
      exact contains_map P f hinj a ha l (andR hl')

theorem erase_map (P : Nat → Bool) (f : Nat → Nat) (hinj : ∀ a b, P a = true → P b = true → f a = f b → a = b)
    (a : Nat) (ha : P a = true) : ∀ l : List Nat, l.all P = true → (l.map f).erase (f a) = (l.erase a).map f
  | [], _ => rfl
  | b :: l, hl => by
    have hl' : (P b && l.all P) = true := hl
    cases hab : (a == b) with
    | true =>
      have e : a = b := Nat.eq_of_beq_eq_true hab
      rw [← e]
      show (f a :: l.map f).erase (f a) = ((a :: l).erase a).map f
      rw [erase_head, erase_head]
    | false =>
      have hf : (f a == f b) = false := by
        cases e : (f a == f b) with
        | false => rfl
        | true =>
          have eab := hinj a b ha (andL hl') (Nat.eq_of_beq_eq_true e)
          rw [eab, show (b == b) = true from FamBal.beq_refl' b] at hab
          exact Bool.noConfusion hab
      show (f b :: l.map f).erase (f a) = ((b :: l).erase a).map f
      rw [erase_tail (f a) (f b) _ hf, erase_tail a b l hab]
      show f b :: (l.map f).erase (f a) = f b :: (l.erase a).map f
      rw [erase_map P f hinj a ha l (andR hl')]

theorem twist_pairs (m' t : Nat) (hg : Nat.gcd t (m' + 1 + 1) = 1) : ∀ (k : Nat) (c : List Nat),
    c.all (inR (m' + 1 + 1)) = true → allPairs (m' + 1 + 1) k c = true →
    allPairs (m' + 1 + 1) k (GaloisOrbit.twist (m' + 1 + 1) t c) = true
  | 0, _, _, h => Bool.noConfusion h
  | _ + 1, [], _, _ => rfl
  | k + 1, x :: l, hr, h => by
    have h' : (l.contains (m' + 1 + 1 - x) && allPairs (m' + 1 + 1) k (l.erase (m' + 1 + 1 - x))) = true := h
    have hr' : (inR (m' + 1 + 1) x && l.all (inR (m' + 1 + 1))) = true := hr
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL hr'))
    have hxm : x < m' + 1 + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    have hy : inR (m' + 1 + 1) (m' + 1 + 1 - x) = true := by
      have c1 := ComplInv.compl_inR (m' + 1) [x] (by show (inR (m' + 1 + 1) x && true) = true; rw [andL hr']; rfl)
      have c2 : (inR (m' + 1 + 1) (m' + 1 + 1 - x) && true) = true := c1
      exact andL c2
    have hinj : ∀ a b, inR (m' + 1 + 1) a = true → inR (m' + 1 + 1) b = true →
        (t * a) % (m' + 1 + 1) = (t * b) % (m' + 1 + 1) → a = b :=
      fun a b ha hb e => twist_inj m' t a b hg (Nat.le_of_ble_eq_true (andR ha)) (Nat.le_of_ble_eq_true (andR hb)) e
    have tp := PairTwist.twist_pair (m' + 1) t x hg hx0 hxm
    show ((GaloisOrbit.twist (m' + 1 + 1) t l).contains (m' + 1 + 1 - (t * x) % (m' + 1 + 1))
      && allPairs (m' + 1 + 1) k ((GaloisOrbit.twist (m' + 1 + 1) t l).erase (m' + 1 + 1 - (t * x) % (m' + 1 + 1)))) = true
    rw [← tp]
    show ((l.map (fun x => (t * x) % (m' + 1 + 1))).contains ((t * (m' + 1 + 1 - x)) % (m' + 1 + 1))
      && allPairs (m' + 1 + 1) k ((l.map (fun x => (t * x) % (m' + 1 + 1))).erase ((t * (m' + 1 + 1 - x)) % (m' + 1 + 1)))) = true
    rw [contains_map _ (fun x => (t * x) % (m' + 1 + 1)) hinj _ hy l (andR hr'),
      erase_map _ (fun x => (t * x) % (m' + 1 + 1)) hinj _ hy l (andR hr'), andL h']
    exact twist_pairs m' t hg k (l.erase (m' + 1 + 1 - x)) (all_erase _ _ l (andR hr')) (andR h')

end TwistPairs

#print axioms TwistPairs.twist_inj
#print axioms TwistPairs.contains_map
#print axioms TwistPairs.erase_map
#print axioms TwistPairs.twist_pairs
