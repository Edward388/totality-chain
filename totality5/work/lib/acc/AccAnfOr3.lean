/-
  lib/acc/AccAnfOr3.lean — T46 shared library (round 1452): OR_n over F_3. Its multilinear normal form has every
  nonempty monomial with coefficient +1 or -1 (co), so a MOD_3 gate over s monotone AND gates computing OR_n on n
  inputs has s * s + 1 >= 2^n (or3_gates), that is s >= 2^(n/2) roughly.
    dl, ev3_dl            the coefficient of the empty monomial only; its evaluation is 1
    co, ev3_co            the normal form of OR_n over F_3
    co_nz                 every nonempty monomial has a nonzero coefficient
    or3_gates             the gate bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfMod3

namespace LibAccAnfOr3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfCount LibAccAnfOr LibAccAnfMod3

def dl : List Bool → Z3
  | [] => .z1
  | false :: S => dl S
  | true :: _ => .z0

def co : List Bool → Z3
  | [] => .z0
  | false :: S => co S
  | true :: S => add3 (dl S) (neg3 (co S))

theorem ev3_dl : ∀ x : List Bool, ev3 dl x = .z1
  | [] => rfl
  | false :: x => by rw [ev3_false]; exact ev3_dl x
  | true :: x => by
    rw [ev3_true]
    show add3 (ev3 dl x) (ev3 (fun S => dl (true :: S)) x) = .z1
    rw [ev3_dl x, show ev3 (fun S => dl (true :: S)) x = .z0 from
      (congrArg sum3 (vals3_congr _ (fun _ => .z0) (fun S => rfl) _)).trans (vals3_zero _)]
    rfl

theorem vals3_neg (c : List Bool → Z3) : ∀ A : List (List Bool),
    sum3 (vals3 (fun S => neg3 (c S)) A) = neg3 (sum3 (vals3 c A))
  | [] => rfl
  | s :: A => by
    show add3 (neg3 (c s)) (sum3 (vals3 (fun S => neg3 (c S)) A)) = neg3 (add3 (c s) (sum3 (vals3 c A)))
    rw [vals3_neg c A]
    cases c s <;> cases sum3 (vals3 c A) <;> rfl

theorem ev3_co : ∀ x : List Bool, ev3 co x = b3 (orL x)
  | [] => rfl
  | false :: x => by rw [ev3_false]; exact ev3_co x
  | true :: x => by
    rw [ev3_true]
    show add3 (ev3 co x) (sum3 (vals3 (fun S => add3 (dl S) (neg3 (co S))) (subs x))) = .z1
    rw [vals3_add, vals3_neg]
    show add3 (ev3 co x) (add3 (ev3 dl x) (neg3 (ev3 co x))) = .z1
    rw [ev3_dl]
    cases ev3 co x <;> rfl

theorem dl_or : ∀ S : List Bool, orL S = true → dl S = .z0
  | [], h => Bool.noConfusion h
  | false :: S, h => dl_or S h
  | true :: _, _ => rfl

theorem co_nor : ∀ S : List Bool, orL S = false → co S = .z0
  | [] , _ => rfl
  | false :: S, h => co_nor S h
  | true :: _, h => Bool.noConfusion h

theorem dl_nor : ∀ S : List Bool, orL S = false → dl S = .z1
  | [] , _ => rfl
  | false :: S, h => dl_nor S h
  | true :: _, h => Bool.noConfusion h

theorem co_nz : ∀ S : List Bool, orL S = true → co S ≠ .z0
  | [], h => Bool.noConfusion h
  | false :: S, h => co_nz S h
  | true :: S, _ => by
    show add3 (dl S) (neg3 (co S)) ≠ .z0
    cases e : orL S with
    | true =>
      rw [dl_or S e]
      have := co_nz S e
      revert this
      cases co S <;> intro h <;> first | exact absurd rfl h | exact fun e' => Z3.noConfusion e'
    | false =>
      rw [dl_nor S e, co_nor S e]
      exact fun e' => Z3.noConfusion e'

/-- **OR_n under MOD_3 needs about 2^(n/2) monotone AND gates**: s * s + 1 >= 2^n. -/
theorem or3_gates (n : Nat) (G : List (List Bool)) (hG : ∀ g, g ∈ G → g.length = n)
    (hc : ∀ x : List Bool, x.length = n → nz3 (Pz x G) = orL x) : 2 ^ n ≤ G.length * G.length + 1 := by
  rw [← len_nz n]
  exact Nat.succ_le_succ (monos3_le_sq n G hG co (fun x hx => by rw [hc x hx, ev3_co]) (nzV n) (dist_nz n)
    (fun S hS => ⟨(nz_prop n S hS).1, co_nz S (nz_prop n S hS).2⟩))

end LibAccAnfOr3

#print axioms LibAccAnfOr3.ev3_dl
#print axioms LibAccAnfOr3.vals3_neg
#print axioms LibAccAnfOr3.ev3_co
#print axioms LibAccAnfOr3.dl_or
#print axioms LibAccAnfOr3.co_nor
#print axioms LibAccAnfOr3.dl_nor
#print axioms LibAccAnfOr3.co_nz
#print axioms LibAccAnfOr3.or3_gates
