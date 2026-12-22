/-
  lib/acc/AccOneGateSw.lean — T46 shared library, P vs NP cell 5' (round 479, wall W63: AccOneGatePP in the sw gate
  form). For any weights a and any phi, phi (md 6 (sw a x 6)) is not (x0 xor x1 xor x2) and (x3 xor x4 xor x5) for all
  x (one_gate_pp_sw): the form of the bottom gates of AccRowSig.C2. Bridge: sw_md (weights reduced mod 6), the 3-bit
  table ub with A3_eq and p3_eq, the input xb u v and sw_xb.
    ub, xb, A3_eq, p3_eq, md_cond, sw_md, sw_xb, one_gate_pp_sw
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOneGatePP
import lib.acc.AccMod2Affine
namespace LibAccOneGateSw
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccOneGatePP (A3 p3 one_gate_pp)

/-- bit i of u < 8. -/
def ub : Nat → Nat → Bool
  | 0, 0 => false
  | 0, 1 => false
  | 0, 2 => false
  | 1, 0 => true
  | 1, 1 => false
  | 1, 2 => false
  | 2, 0 => false
  | 2, 1 => true
  | 2, 2 => false
  | 3, 0 => true
  | 3, 1 => true
  | 3, 2 => false
  | 4, 0 => false
  | 4, 1 => false
  | 4, 2 => true
  | 5, 0 => true
  | 5, 1 => false
  | 5, 2 => true
  | 6, 0 => false
  | 6, 1 => true
  | 6, 2 => true
  | 7, 0 => true
  | 7, 1 => true
  | 7, 2 => true
  | _, _ => false

def xb (u v : Nat) : Nat → Bool
  | 0 => ub u 0
  | 1 => ub u 1
  | 2 => ub u 2
  | 3 => ub v 0
  | 4 => ub v 1
  | 5 => ub v 2
  | _ + 6 => false

theorem A3_eq (a0 a1 a2 : Nat) : ∀ u, u < 8 →
    A3 a0 a1 a2 u = cond (ub u 0) a0 0 + cond (ub u 1) a1 0 + cond (ub u 2) a2 0
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => (Nat.zero_add a1).symm
  | 3, _ => rfl
  | 4, _ => by show a2 = 0 + 0 + a2; rw [Nat.zero_add]
  | 5, _ => rfl
  | 6, _ => by show a1 + a2 = 0 + a1 + a2; rw [Nat.zero_add]
  | 7, _ => rfl
  | k + 8, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 8 k))

theorem p3_eq : ∀ u, u < 8 → p3 u = xor (ub u 0) (xor (ub u 1) (ub u 2))
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | k + 8, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 8 k))

theorem md_cond (b : Bool) (c : Nat) : md 6 (cond b c 0) = md 6 (cond b (md 6 c) 0) := by
  cases b
  · rfl
  · exact (md_md (by decide : 0 < 6) c).symm

theorem sw_md (a : Nat → Nat) (x : Nat → Bool) : ∀ n, md 6 (sw a x n) = md 6 (sw (fun i => md 6 (a i)) x n)
  | 0 => rfl
  | n + 1 => by
    show md 6 (sw a x n + cond (x n) (a n) 0) = md 6 (sw (fun i => md 6 (a i)) x n + cond (x n) (md 6 (a n)) 0)
    rw [md_add (by decide : 0 < 6), sw_md a x n, md_cond, ← md_add (by decide : 0 < 6)]

theorem sw_xb (a : Nat → Nat) (u v : Nat) (hu : u < 8) (hv : v < 8) :
    sw a (xb u v) 6 = A3 (a 0) (a 1) (a 2) u + A3 (a 3) (a 4) (a 5) v := by
  rw [A3_eq _ _ _ u hu, A3_eq _ _ _ v hv]
  show 0 + cond (ub u 0) (a 0) 0 + cond (ub u 1) (a 1) 0 + cond (ub u 2) (a 2) 0 + cond (ub v 0) (a 3) 0
    + cond (ub v 1) (a 4) 0 + cond (ub v 2) (a 5) 0 = _
  lib_nat

/-- **One MOD_6 gate (sw form) cannot compute the product of two 3-bit parities.** -/
theorem one_gate_pp_sw (a : Nat → Nat) (φ : Nat → Bool)
    (h : ∀ x : Nat → Bool, φ (md 6 (sw a x 6)) = (xor (x 0) (xor (x 1) (x 2)) && xor (x 3) (xor (x 4) (x 5)))) :
    False := by
  have h6 : (0 : Nat) < 6 := by decide
  apply one_gate_pp (md 6 (a 0)) (md 6 (a 1)) (md 6 (a 2)) (md 6 (a 3)) (md 6 (a 4)) (md 6 (a 5))
    (md_lt h6 _) (md_lt h6 _) (md_lt h6 _) (md_lt h6 _) (md_lt h6 _) (md_lt h6 _) φ
  intro u v hu hv
  have e := h (xb u v)
  rw [sw_md, sw_xb _ u v hu hv] at e
  rw [LibNatMod.mod_eq_md h6, p3_eq u hu, p3_eq v hv]
  exact e

end LibAccOneGateSw

#print axioms LibAccOneGateSw.A3_eq
#print axioms LibAccOneGateSw.p3_eq
#print axioms LibAccOneGateSw.md_cond
#print axioms LibAccOneGateSw.sw_md
#print axioms LibAccOneGateSw.sw_xb
#print axioms LibAccOneGateSw.one_gate_pp_sw
