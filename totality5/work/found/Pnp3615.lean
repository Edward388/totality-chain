/-
  T330 piece 3615. found/Pnp3615 -- H67 route (i), step 8f-7u (path P6): parameters for the seedless decider.
  The seedless decider (Sn3576.dec_linNo, gen_seedless.py) needs numeric conditions on its parameters. For any L >= 1
  take c = 8 L + 64, l = 22 (c + 2), M = L l + c + 1, N = L l, and for the circuit-size side k = 2 n + 3, h = n + 1,
  E = 15. Then every condition holds: hkh and hN0 (par_hkh, par_hN0), hb and hl (par_hb, par_hl, from
  4^j 15^(22 j) <= 16^(22 j)), hM and hRl (par_hM, par_hRl), and the Lautemann condition hcM at every level m < M
  (par_hcM, from (B + 1)^2 < 2^c with B = M (l L + 2) <= 2^22 L^4 - 1). All parameters are polynomials in L.
    * cF, lF, MF, NF, key16, hbG, hbL, par_hb, par_hl, par_hkh, par_hN0, par_hM, par_hRl, g_mulAdd, g_L1–g_L5, bB, sq_le, pow8, hcM_u, par_hcM.
  CIC dependence: none.
-/
import found.Pnp3610
import found.Pnp2549
import found.Pnp2269
import found.Pnp2610
import found.Owf12
import found.Owf48
import lib.Semi
namespace Found.Pnp3615
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp3610 (lwF)

def cF (L : Nat) : Nat := 8 * L + 64
def lF (L : Nat) : Nat := 22 * (cF L + 2)
def MF (L : Nat) : Nat := L * lF L + cF L + 1
def NF (L : Nat) : Nat := L * lF L

theorem key16 : 4 * 15 ^ 22 <= 16 ^ 22 := Found.Owf48.ble_t _ _ rfl

theorem hbG (C D : Nat) (hk : 4 * C <= D) : forall j : Nat, 4 ^ j * C ^ j <= D ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by
    have e : 4 ^ (j + 1) * C ^ (j + 1) = (4 ^ j * C ^ j) * (4 * C) := by
      show 4 ^ j * 4 * (C ^ j * C) = _
      generalize 4 ^ j = A
      generalize C ^ j = B
      lib_nat
    rw [e]
    exact Nat.mul_le_mul (hbG C D hk j) hk

theorem hbL (j : Nat) : 4 ^ j * 15 ^ (22 * j) <= 16 ^ (22 * j) := by
  rw [Found.Owf12.pow_mul' 15 22 j, Found.Owf12.pow_mul' 16 22 j]
  exact hbG _ _ key16 j

theorem four_pow (c : Nat) : 2 * (pow2 c * pow2 c * 2) = 4 ^ (c + 1) := by
  rw [Found.Owf120.pow2_pow]
  have e : 2 ^ c * 2 ^ c = 4 ^ c := (Found.Pnp2581.pow_mul' 2 2 c).symm
  show 2 * (2 ^ c * 2 ^ c * 2) = 4 ^ c * 4
  rw [e]
  generalize 4 ^ c = A
  lib_nat

/-- **hb.** -/
theorem par_hb (c : Nat) : 2 * (pow2 c * pow2 c * 2) * 15 ^ (22 * (c + 2)) <= (15 + 1) ^ (22 * (c + 2)) := by
  rw [four_pow]
  have h1 : 4 ^ (c + 1) <= 4 ^ (c + 2) := Found.Pnp2610.pow_mono 4 (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))) (c + 1) (c + 2) (Nat.le_succ _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (hbL (c + 2))

theorem pow_two_le (x : Nat) : 2 ^ x + 1 <= 2 ^ (x + 1) := by
  have h : 1 <= 2 ^ x := Found.Pnp2610.pow_mono 2 (Nat.le_succ 1) 0 x (Nat.zero_le x)
  show 2 ^ x + 1 <= 2 ^ x * 2
  rw [Nat.mul_two]
  exact Nat.add_le_add_left h _

/-- **hl.** -/
theorem par_hl (c : Nat) : 2 * (pow2 c * pow2 c * 2) + 1 <= 2 ^ (22 * (c + 2)) := by
  rw [four_pow]
  have e : 4 ^ (c + 1) = 2 ^ (2 * (c + 1)) := (Found.Owf12.pow_mul' 2 2 (c + 1)).symm
  rw [e]
  refine Nat.le_trans (pow_two_le _) (Found.Pnp2610.pow_mono 2 (Nat.le_succ 1) _ _ ?_)
  have e2 : 22 * (c + 2) = (2 * (c + 1) + 1) + (20 * c + 41) := by lib_nat
  rw [e2]
  exact Nat.le_add_right _ _

/-- **hkh.** -/
theorem par_hkh (n : Nat) : (2 * n + 3) + 1 = ((n + 1) + 1) + ((n + 1) + 1) := by lib_nat

/-- **hN0.** -/
theorem par_hN0 (n : Nat) : (Found.Pnp8.allBits (n + 1)).length * 2 ^ (2 * n + 3) < (15 + 1) ^ ((n + 1) + 1) := by
  rw [Found.Pnp2269.len_allB]
  rw [← Found.Owf12.pow_add' 2 (n + 1) (2 * n + 3)]
  have e : (15 + 1) ^ ((n + 1) + 1) = 2 ^ (4 * ((n + 1) + 1)) := (Found.Owf12.pow_mul' 2 4 ((n + 1) + 1)).symm
  rw [e, ← Found.Owf120.pow2_pow, ← Found.Owf120.pow2_pow]
  refine Found.Pnp3610.pow2_lt _ _ ?_
  have e2 : 4 * ((n + 1) + 1) = ((n + 1) + (2 * n + 3)) + (n + 4) := by lib_nat
  rw [e2]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

/-- **hM.** -/
theorem par_hM (L l c : Nat) : ((2 ^ L) ^ l + 1) * pow2 c <= pow2 (L * l + c + 1) := by
  rw [← Found.Owf12.pow_mul' 2 L l, Found.Owf120.pow2_pow, Found.Owf120.pow2_pow]
  have e : 2 ^ (L * l + c + 1) = 2 ^ (L * l + 1) * 2 ^ c := by
    rw [← Found.Owf12.pow_add' 2 (L * l + 1) c]
    have e3 : L * l + c + 1 = L * l + 1 + c := by lib_nat
    rw [e3]
  rw [e]
  exact Nat.mul_le_mul_right _ (pow_two_le _)

/-- **hRl.** -/
theorem par_hRl (L l : Nat) : (2 ^ L) ^ l <= 2 ^ (L * l) := Nat.le_of_eq (Found.Owf12.pow_mul' 2 L l).symm

theorem g_mulAdd (a b c x : Nat) : a * (b * x + c) = a * b * x + a * c := by lib_nat

theorem g_L1 (a b x : Nat) (h : 1 <= x) : a * x + b <= (a + b) * x := by
  have e : a * x + b * x = (a + b) * x := by lib_nat
  rw [← e]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b h) _

theorem g_L2 (a b x : Nat) (h : 1 <= x) : x * (a * x) + b * x <= (a + b) * (x * x) := by
  have e1 : x * (a * x) = a * (x * x) := by lib_nat
  have e : a * (x * x) + b * (x * x) = (a + b) * (x * x) := by lib_nat
  rw [e1, ← e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right x h)) _

theorem g_L3 (a x : Nat) (h : 1 <= x) : a * x * x + 2 <= (a + 2) * (x * x) := by
  have hx : 1 <= x * x := Nat.mul_le_mul h h
  have e1 : a * x * x = a * (x * x) := by lib_nat
  have e : a * (x * x) + 2 * (x * x) = (a + 2) * (x * x) := by lib_nat
  rw [e1, ← e]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hx) _

theorem g_L4 (a b X : Nat) (h : 1 <= X) : a * X * (b * X) + 1 <= (a * b + 1) * (X * X) := by
  have hX : 1 <= X * X := Nat.mul_le_mul h h
  have e1 : a * X * (b * X) = a * b * (X * X) := by lib_nat
  have e : a * b * (X * X) + 1 * (X * X) = (a * b + 1) * (X * X) := by lib_nat
  rw [e1, ← e]
  exact Nat.add_le_add_left (Nat.le_trans hX (Nat.le_of_eq (Nat.one_mul _).symm)) _

/-- the bound B + 1 <= 2^22 L^4 for B = M (l L + 2). -/
theorem bB (u : Nat) :
    MF (u + 1) * (lF (u + 1) * (u + 1) + 2) + 1 <= 4194304 * ((u + 1) * (u + 1) * ((u + 1) * (u + 1))) := by
  generalize hx : u + 1 = x
  have h1 : 1 <= x := hx ▸ Nat.succ_pos u
  have hl : lF x <= 1628 * x := by
    show 22 * (8 * x + 66) <= 1628 * x
    rw [g_mulAdd 22 8 66 x]
    exact g_L1 176 1452 x h1
  have hM : MF x <= 1701 * (x * x) := by
    show x * lF x + (8 * x + 64) + 1 <= 1701 * (x * x)
    have h2 : (8 * x + 64) + 1 <= 73 * x := g_L1 8 65 x h1
    refine Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _)) (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left x hl) h2) ?_)
    exact g_L2 1628 73 x h1
  have hP : lF x * x + 2 <= 1630 * (x * x) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right x hl) 2) (g_L3 1628 x h1)
  have hX : 1 <= x * x := Nat.mul_le_mul h1 h1
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul hM hP) 1) (Nat.le_trans (g_L4 1701 1630 (x * x) hX) ?_)
  exact Nat.mul_le_mul_right _ (Found.Owf48.ble_t _ _ rfl)

theorem g_L5 (K Y T : Nat) (hZ : 1 <= Y * Y) (hK : K * K + 1 <= T) : K * Y * (K * Y) < Y * Y * T := by
  have e : K * Y * (K * Y) = K * K * (Y * Y) := by lib_nat
  have e2 : K * K * (Y * Y) + Y * Y = (K * K + 1) * (Y * Y) := by lib_nat
  rw [e]
  refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hZ) ?_
  rw [e2, Nat.mul_comm (Y * Y)]
  exact Nat.mul_le_mul_right _ hK

theorem sq_le (x y : Nat) (h : x <= y) : x * x <= y * y := Nat.mul_le_mul h h

theorem pow8 (w : Nat) : 2 ^ (8 * w) = 2 ^ w * 2 ^ w * (2 ^ w * 2 ^ w) * (2 ^ w * 2 ^ w * (2 ^ w * 2 ^ w)) := by
  rw [Nat.mul_comm 8 w, Found.Owf12.pow_mul' 2 w 8]
  generalize 2 ^ w = z
  show 1 * z * z * z * z * z * z * z * z = _
  lib_nat

theorem hcM_u (u : Nat) :
    forall m, m < MF (u + 1) -> (lwF (lF (u + 1)) (u + 1) m + 1) * lwF (lF (u + 1)) (u + 1) m + 1 < 2 ^ (cF (u + 1)) := by
  intro m hm
  have hlw : lwF (lF (u + 1)) (u + 1) m <= MF (u + 1) * (lF (u + 1) * (u + 1) + 2) := by
    have e : lwF (lF (u + 1)) (u + 1) m = m * (lF (u + 1) * (u + 1) + 2) := by
      show m * (lF (u + 1) * (u + 1) + 1) + m = _
      generalize lF (u + 1) * (u + 1) = A
      lib_nat
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hm)
  have hB := bB u
  generalize MF (u + 1) * (lF (u + 1) * (u + 1) + 2) = B at hlw hB
  generalize lwF (lF (u + 1)) (u + 1) m = w at hlw
  have h1 : (w + 1) * w + 1 <= (B + 1) * (B + 1) := by
    have e : (w + 1) * w + (w + 1) = (w + 1) * (w + 1) := by lib_nat
    refine Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le w)) _) ?_
    rw [e]
    exact sq_le _ _ (Nat.succ_le_succ hlw)
  have hu : u + 1 <= 2 ^ (u + 1) := Nat.le_of_lt (Found.Pnp2549.lt_pow2 (u + 1))
  have h3 : (u + 1) * (u + 1) * ((u + 1) * (u + 1)) <= 2 ^ (u + 1) * 2 ^ (u + 1) * (2 ^ (u + 1) * 2 ^ (u + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hu hu) (Nat.mul_le_mul hu hu)
  have h4 := sq_le _ _ (Nat.le_trans hB (Nat.mul_le_mul_left 4194304 h3))
  refine Nat.lt_of_le_of_lt (Nat.le_trans h1 h4) ?_
  show _ < 2 ^ (8 * (u + 1) + 64)
  rw [Found.Owf12.pow_add' 2 (8 * (u + 1)) 64, pow8]
  have hz : 1 <= 2 ^ (u + 1) := Found.Pnp2610.pow_mono 2 (Nat.le_succ 1) 0 (u + 1) (Nat.zero_le _)
  have hP : 1 <= 2 ^ (u + 1) * 2 ^ (u + 1) * (2 ^ (u + 1) * 2 ^ (u + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hz hz) (Nat.mul_le_mul hz hz)
  generalize 2 ^ (u + 1) * 2 ^ (u + 1) * (2 ^ (u + 1) * 2 ^ (u + 1)) = Y at hP
  exact g_L5 4194304 Y (2 ^ 64) (Nat.mul_le_mul hP hP) (Found.Owf48.ble_t _ _ rfl)

/-- **hcM: the Lautemann condition at every level below M.** -/
theorem par_hcM (L : Nat) (hL : 1 <= L) :
    forall m, m < MF L -> (lwF (lF L) L m + 1) * lwF (lF L) L m + 1 < 2 ^ (cF L) :=
  match L, hL with
  | u + 1, _ => hcM_u u

end Found.Pnp3615

#print axioms Found.Pnp3615.key16
#print axioms Found.Pnp3615.hbG
#print axioms Found.Pnp3615.hbL
#print axioms Found.Pnp3615.four_pow
#print axioms Found.Pnp3615.par_hb
#print axioms Found.Pnp3615.pow_two_le
#print axioms Found.Pnp3615.par_hl
#print axioms Found.Pnp3615.par_hkh
#print axioms Found.Pnp3615.par_hN0
#print axioms Found.Pnp3615.par_hM
#print axioms Found.Pnp3615.par_hRl
#print axioms Found.Pnp3615.g_mulAdd
#print axioms Found.Pnp3615.g_L1
#print axioms Found.Pnp3615.g_L2
#print axioms Found.Pnp3615.g_L3
#print axioms Found.Pnp3615.g_L4
#print axioms Found.Pnp3615.bB
#print axioms Found.Pnp3615.g_L5
#print axioms Found.Pnp3615.sq_le
#print axioms Found.Pnp3615.pow8
#print axioms Found.Pnp3615.hcM_u
#print axioms Found.Pnp3615.par_hcM
