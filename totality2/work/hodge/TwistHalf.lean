/-
  hodge/TwistHalf.lean — T41 cycle 1387 (goal G818 — done): the half-above-m/2 law for every Galois twist, odd
  degree. For m = 2j + 3, a unit t and c balanced with entries in (0, m):
    mul_red      ⟨⟨u⟩·x⟩ = ⟨u·x⟩
    tsum_red     T_{⟨u⟩}(c) = T_u(c);   tsum_tw   T_s(t·c) = T_{st}(c)
    twist_bal    t·c = (⟨t c_i⟩)_i is balanced (UnitMul.unit_mul, bal_unit)
    twist_inR    its entries lie in (0, m) (PairTwist.twist_pos)
    twist_half   2·#{i : 2⟨t c_i⟩ ≥ m} = |c|   for every unit t,
  the classical form of the Hodge condition (for every t, exactly half of the ⟨t a_i⟩ lie in the upper half), here
  derived from the balance equations (HalfBig applied to t·c).

  Lean 4 core plus hodge/HalfBig, hodge/PairTwist, hodge/GaloisOrbit (twist, mul_mod), hodge/UnitMul (unit_mul),
  hodge/Pullback (len_map).
-/
import hodge.HalfBig
import hodge.PairTwist
import hodge.GaloisOrbit
import hodge.UnitMul
import hodge.Pullback

namespace TwistHalf
open Indecomp PairsSplit HalfBig

theorem mul_red (m' u x : Nat) : ((u % (m' + 1)) * x) % (m' + 1) = (u * x) % (m' + 1) := by
  have h := GaloisOrbit.mul_mod m' x u 1
  rw [Nat.mul_one, Nat.mul_one] at h
  rw [Nat.mul_comm (u % (m' + 1)) x, h, Nat.mul_comm x u]

theorem tsum_red (m' u : Nat) : ∀ c : List Nat, tsum (m' + 1) (u % (m' + 1)) c = tsum (m' + 1) u c
  | [] => rfl
  | x :: c => by
    show ((u % (m' + 1)) * x) % (m' + 1) + tsum (m' + 1) (u % (m' + 1)) c = (u * x) % (m' + 1) + tsum (m' + 1) u c
    rw [mul_red, tsum_red m' u c]

theorem tsum_tw (m' s t : Nat) : ∀ c : List Nat,
    tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c) = tsum (m' + 1) (s * t) c
  | [] => rfl
  | x :: c => by
    show (s * ((t * x) % (m' + 1))) % (m' + 1) + tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c)
      = ((s * t) * x) % (m' + 1) + tsum (m' + 1) (s * t) c
    rw [GaloisOrbit.mul_mod, tsum_tw m' s t c]

theorem twist_bal (m' t : Nat) (c : List Nat) (ht : Nat.gcd t (m' + 1) = 1) (hb : bal (m' + 1) c = true) :
    bal (m' + 1) (GaloisOrbit.twist (m' + 1) t c) = true := by
  show ((List.range (m' + 1)).filter (fun s => Nat.beq (Nat.gcd s (m' + 1)) 1)).all
    (fun s => Nat.beq (tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c) + tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c))
      ((GaloisOrbit.twist (m' + 1) t c).length * (m' + 1))) = true
  apply FamBal.all_filter
  intro s hs
  have hs' : Nat.gcd s (m' + 1) = 1 := Nat.eq_of_beq_eq_true hs
  have hu := UnitMul.unit_mul s t (m' + 1) (Nat.succ_pos m') hs' ht
  have hlt : (s * t) % (m' + 1) < m' + 1 := by rw [← ESChain.rem_eq_mod]; exact QRChain.rem_lt' m' _
  have b := FamIndec3.bal_unit (m' + 1) ((s * t) % (m' + 1)) c hb hlt hu
  rw [tsum_red] at b
  show Nat.beq (tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c) + tsum (m' + 1) s (GaloisOrbit.twist (m' + 1) t c))
    ((c.map (fun x => (t * x) % (m' + 1))).length * (m' + 1)) = true
  rw [tsum_tw, Pullback.len_map, b]
  exact FamBal.beq_refl' _

theorem twist_inR (m' t : Nat) (ht : Nat.gcd t (m' + 1) = 1) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    (GaloisOrbit.twist (m' + 1) t c).all (inR (m' + 1)) = true
  | [], _ => rfl
  | x :: c, h => by
    have h' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := h
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL h'))
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL h'))
    have p0 := PairTwist.twist_pos m' t x ht hx0 hxm
    have pl : (t * x) % (m' + 1) < m' + 1 := by rw [← ESChain.rem_eq_mod]; exact QRChain.rem_lt' m' _
    show (inR (m' + 1) ((t * x) % (m' + 1)) && (GaloisOrbit.twist (m' + 1) t c).all (inR (m' + 1))) = true
    rw [twist_inR m' t ht c (andR h')]
    show ((Nat.blt 0 ((t * x) % (m' + 1)) && Nat.blt ((t * x) % (m' + 1)) (m' + 1)) && true) = true
    have e1 : Nat.blt 0 ((t * x) % (m' + 1)) = true := Nat.ble_eq_true_of_le p0
    have e2 : Nat.blt ((t * x) % (m' + 1)) (m' + 1) = true := Nat.ble_eq_true_of_le pl
    rw [e1, e2]
    rfl

theorem twist_half (j t : Nat) (c : List Nat) (ht : Nat.gcd t (2 * j + 3) = 1)
    (hr : c.all (inR (2 * j + 3)) = true) (hb : bal (2 * j + 3) c = true) :
    2 * big (2 * j + 3) (GaloisOrbit.twist (2 * j + 3) t c) = c.length := by
  have h := half_big j (GaloisOrbit.twist (2 * j + 3) t c) (twist_inR (2 * j + 2) t ht c hr) (twist_bal (2 * j + 2) t c ht hb)
  rw [h]
  exact Pullback.len_map _ c

end TwistHalf

#print axioms TwistHalf.mul_red
#print axioms TwistHalf.tsum_red
#print axioms TwistHalf.tsum_tw
#print axioms TwistHalf.twist_bal
#print axioms TwistHalf.twist_inR
#print axioms TwistHalf.twist_half
