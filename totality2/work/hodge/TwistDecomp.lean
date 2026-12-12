/-
  hodge/TwistDecomp.lean — T41 cycle 807 (goal G517): decomposability is carried by unit twists, every m:
  if c splits into two nonempty balanced parts, so does t·c (gcd t m = 1). Hence indec m (t·c) ⇒ indec m c, and
  the indecomposable lists (IndecSmall, Open148, Seeds5) are unions of unit orbits.

  Lean 4 core plus hodge/TwistBal (tw, bal_twist), hodge/Indecomp (splits, indec).
    splits_map     splits (map f c) = map (map f × map f) (splits c)
    all_false      l.all g = false ⇔ some element fails (Bool, by induction)
    decomp_twist   indec m (tw m t c) = true ⇒ indec m c = true
-/
import hodge.TwistBal

namespace TwistDecomp
open Indecomp TwistBal

def pm (f : Nat → Nat) (p : List Nat × List Nat) : List Nat × List Nat := (p.1.map f, p.2.map f)

theorem flatMap_map (f : Nat → Nat) : ∀ (L : List (List Nat × List Nat)) (x : Nat),
    (L.map (pm f)).flatMap (fun p => [(f x :: p.1, p.2), (p.1, f x :: p.2)])
      = (L.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).map (pm f)
  | [], _ => rfl
  | p :: L, x => by
    show (f x :: (p.1.map f), p.2.map f) :: (p.1.map f, f x :: p.2.map f) ::
        (L.map (pm f)).flatMap (fun p => [(f x :: p.1, p.2), (p.1, f x :: p.2)])
      = (pm f (x :: p.1, p.2)) :: (pm f (p.1, x :: p.2)) ::
        (L.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).map (pm f)
    rw [flatMap_map f L x]; rfl

theorem splits_map (f : Nat → Nat) : ∀ c : List Nat, splits (c.map f) = (splits c).map (pm f)
  | [] => rfl
  | x :: c => by
    show (splits (c.map f)).flatMap (fun p => [(f x :: p.1, p.2), (p.1, f x :: p.2)])
      = ((splits c).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).map (pm f)
    rw [splits_map f c, flatMap_map]

theorem all_map {α β : Type} (f : α → β) (g : β → Bool) : ∀ L : List α, (L.map f).all g = L.all (fun a => g (f a))
  | [] => rfl
  | a :: L => by show (g (f a) && (L.map f).all g) = (g (f a) && L.all _); rw [all_map f g L]

theorem all_imp' {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ L : List α, L.all p = true → L.all q = true :=
  HalfGeneral.all_imp p q h

theorem isEmpty_map (f : Nat → Nat) : ∀ l : List Nat, (l.map f).isEmpty = l.isEmpty
  | [] => rfl
  | _ :: _ => rfl

theorem decomp_twist (m t : Nat) (hm : 0 < m) (ht : Nat.gcd t m = 1) (c : List Nat)
    (h : indec m (tw m t c) = true) : indec m c = true := by
  unfold indec at *
  unfold tw at h
  rw [splits_map, all_map] at h
  apply all_imp' _ _ _ _ h
  intro p hp
  have hp' : ((p.1.map (fun x => (t * x) % m)).isEmpty || (p.2.map (fun x => (t * x) % m)).isEmpty
      || !(bal m (p.1.map (fun x => (t * x) % m)) && bal m (p.2.map (fun x => (t * x) % m)))) = true := hp
  rw [isEmpty_map, isEmpty_map] at hp'
  cases e1 : p.1.isEmpty with
  | true => show (true || _ || _) = true; rfl
  | false =>
    cases e2 : p.2.isEmpty with
    | true => show (false || true || _) = true; rfl
    | false =>
      rw [e1, e2] at hp'
      show (false || false || !(bal m p.1 && bal m p.2)) = true
      cases b1 : bal m p.1 with
      | false => rfl
      | true =>
        cases b2 : bal m p.2 with
        | false => rfl
        | true =>
          have t1 := bal_twist m t hm ht p.1 b1
          have t2 := bal_twist m t hm ht p.2 b2
          unfold tw at t1 t2
          rw [t1, t2] at hp'
          exact Bool.noConfusion hp'

end TwistDecomp

#print axioms TwistDecomp.flatMap_map
#print axioms TwistDecomp.splits_map
#print axioms TwistDecomp.all_map
#print axioms TwistDecomp.all_imp'
#print axioms TwistDecomp.isEmpty_map
#print axioms TwistDecomp.decomp_twist
