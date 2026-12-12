/-
  lib/EZNat.lean — T46 shared library: naturality of the Eilenberg–Zilber pull-back (agent1 SC S4e, Künneth).
  For vertex maps f, g and a vertex map h of X × Y with h (pr x y) = pr (f x) (g y):
    walk_map     h maps the shuffle path of (a, b) to the shuffle path of (f a, g b)
    ezp_nat      EZ^*(h^*θ)(a, b) = EZ^*θ(f a, g b)
    tz_nat       the same for the tensor coboundary δ⊗(EZ^*·)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZCob
import lib.WalkFace

namespace LibEZNat
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibShufPath LibAWEZ LibShufSign LibEZCobAux

variable (pr : Nat → Nat → Nat) (f g h : Nat → Nat) (hh : ∀ x y, h (pr x y) = pr (f x) (g y))

include hh in
theorem walk_map : ∀ (a b : List Nat) (w : List Bool), (walk pr a b w).map h = walk pr (a.map f) (b.map g) w
  | [], b, w => by
    show (walk pr [] b w).map h = walk pr [] (b.map g) w
    rw [LibWalkFace.walk_nil_l, LibWalkFace.walk_nil_l]; rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => by
    show (walk pr _ [] _).map h = walk pr _ [] _
    rw [LibWalkFace.walk_nil_r, LibWalkFace.walk_nil_r]; rfl
  | x :: _, y :: _, [] => by
    show [h (pr x y)] = [pr (f x) (g y)]
    rw [hh]
  | x :: a, y :: b, true :: w => by
    show h (pr x y) :: (walk pr a (y :: b) w).map h = pr (f x) (g y) :: walk pr (a.map f) (g y :: b.map g) w
    rw [hh, walk_map a (y :: b) w]; rfl
  | x :: a, y :: b, false :: w => by
    show h (pr x y) :: (walk pr (x :: a) b w).map h = pr (f x) (g y) :: walk pr (f x :: a.map f) (b.map g) w
    rw [hh, walk_map (x :: a) b w]; rfl

variable {R : Type} (K : CRing R)

include hh in
/-- **naturality of EZ^***. -/
theorem ezp_nat (P Q : Nat) (θ : List Nat → R) (a b : List Nat) :
    ezp K pr P Q (pull h θ) a b = ezp K pr P Q θ (a.map f) (b.map g) :=
  sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (ssg K w) (θ ((walk pr a b w).map h)) = K.mul (ssg K w) (θ (walk pr (a.map f) (b.map g) w))
    rw [walk_map pr f g h hh]) _

include hh in
theorem tz_nat : ∀ (P Q : Nat) (θ : List Nat → R) (a b : List Nat),
    tz K pr P Q (pull h θ) a b = tz K pr P Q θ (a.map f) (b.map g)
  | 0, 0, _, _, _ => rfl
  | 0, q + 1, θ, a, b => by
    show sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr 0 q (pull h θ) a (del b j))) (rng (q + 2))
      = sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr 0 q θ (a.map f) (del (b.map g) j))) (rng (q + 2))
    exact sum_ext (toSemi K) _ _ (fun j => by rw [ezp_nat pr f g h hh K, del_map]) _
  | p + 1, 0, θ, a, b => by
    show sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p 0 (pull h θ) (del a i) b)) (rng (p + 2))
      = sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p 0 θ (del (a.map f) i) (b.map g))) (rng (p + 2))
    exact sum_ext (toSemi K) _ _ (fun i => by rw [ezp_nat pr f g h hh K, del_map]) _
  | p + 1, q + 1, θ, a, b => by
    show K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p (q + 1) (pull h θ) (del a i) b)) (rng (p + 2)))
        (K.mul (sg K (p + 1)) (sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr (p + 1) q (pull h θ) a (del b j))) (rng (q + 2))))
      = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p (q + 1) θ (del (a.map f) i) (b.map g))) (rng (p + 2)))
        (K.mul (sg K (p + 1)) (sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr (p + 1) q θ (a.map f) (del (b.map g) j))) (rng (q + 2))))
    have e1 : sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p (q + 1) (pull h θ) (del a i) b)) (rng (p + 2))
        = sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p (q + 1) θ (del (a.map f) i) (b.map g))) (rng (p + 2)) :=
      sum_ext (toSemi K) _ _ (fun i => by rw [ezp_nat pr f g h hh K, del_map]) _
    have e2 : sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr (p + 1) q (pull h θ) a (del b j))) (rng (q + 2))
        = sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr (p + 1) q θ (a.map f) (del (b.map g) j))) (rng (q + 2)) :=
      sum_ext (toSemi K) _ _ (fun j => by rw [ezp_nat pr f g h hh K, del_map]) _
    rw [e1, e2]

end LibEZNat

#print axioms LibEZNat.walk_map
#print axioms LibEZNat.ezp_nat
#print axioms LibEZNat.tz_nat
