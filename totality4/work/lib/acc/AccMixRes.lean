/-
  lib/acc/AccMixRes.lean — T46 shared library, P vs NP cell 5' (round 780). **Residues for the mixed-weight window.**
  Gm_mem: for capped counts a in {0..3}^4 and residues u in {0..5}^4 with u_k = 0 wherever a_k = 0, the bit
  (Nof u mod 6) * 6 + Oof u of the subgroup mask Gm (supp a) is set (checked by rfl). per_md: a period-6 function
  reads f v = f (v mod 6). pow_res: for period-6 g, D1^(j+2) g = D1^(k+2) g whenever j = k mod 6. cap3 caps a count
  at 3; big_cap: counts with sum >= 6 have big capped counts. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixWinP
namespace LibAccMixRes
set_option autoImplicit false
open LibMod (md dv spec md_lt)
open LibAccMixDiff (Dw Dpow Dw_congr Dpow_congr Per6 Dpow_per)
open LibAccMixPow (Dpow_add)
open LibAccMixW (Wp Wp_pow pow_mod6)
open LibAccMixWin (anyB allB bit Gm Nof Oof supp big)
open LibAccMixBridge (allB_get)

def zc (a u : Nat) : Bool := Nat.beq a 0 && !Nat.beq u 0

set_option maxHeartbeats 0 in
theorem Gm_all : (allB 4 fun a0 => allB 4 fun a1 => allB 4 fun a2 => allB 4 fun a3 =>
    allB 6 fun u0 => allB 6 fun u1 => allB 6 fun u2 => allB 6 fun u3 =>
      zc a0 u0 || zc a1 u1 || zc a2 u2 || zc a3 u3 ||
        bit (Gm (supp a0 a1 a2 a3)) (Nof u0 u1 u2 u3 % 6 * 6 + Oof u2 u3)) = true := rfl

theorem or_false_l (x y : Bool) (h : (x || y) = true) (hx : x = false) : y = true := by
  rw [hx] at h; exact h

theorem zc_f (a u : Nat) (h : a = 0 → u = 0) : zc a u = false := by
  show (Nat.beq a 0 && !Nat.beq u 0) = false
  cases e : Nat.beq a 0
  · rfl
  · rw [h (LibMod.beq_true e), LibMod.beq_self]; rfl

theorem Gm_mem (a0 a1 a2 a3 u0 u1 u2 u3 : Nat) (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (h3 : a3 < 4)
    (k0 : u0 < 6) (k1 : u1 < 6) (k2 : u2 < 6) (k3 : u3 < 6)
    (z0 : a0 = 0 → u0 = 0) (z1 : a1 = 0 → u1 = 0) (z2 : a2 = 0 → u2 = 0) (z3 : a3 = 0 → u3 = 0) :
    bit (Gm (supp a0 a1 a2 a3)) (Nof u0 u1 u2 u3 % 6 * 6 + Oof u2 u3) = true := by
  have c := allB_get _ 6 (allB_get _ 6 (allB_get _ 6 (allB_get _ 6 (allB_get _ 4 (allB_get _ 4 (allB_get _ 4
    (allB_get _ 4 Gm_all a0 h0) a1 h1) a2 h2) a3 h3) u0 k0) u1 k1) u2 k2) u3 k3
  rw [zc_f a0 u0 z0, zc_f a1 u1 z1, zc_f a2 u2 z2, zc_f a3 u3 z3] at c
  exact c

theorem per_mul (f : Nat → Bool) (hf : Per6 f) (r : Nat) : ∀ q, f (r + 6 * q) = f r
  | 0 => rfl
  | q + 1 => by
    have e : r + 6 * (q + 1) = r + 6 * q + 6 := by rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [e, hf]; exact per_mul f hf r q

theorem per_md (f : Nat → Bool) (hf : Per6 f) (v : Nat) : f v = f (md 6 v) := by
  have e : v = md 6 v + 6 * dv 6 v := by
    have s := spec 6 v
    rw [Nat.add_comm]; exact s
  conv => lhs; rw [e]
  exact per_mul f hf _ _

theorem pow_mul6 (f : Nat → Bool) (hf : Per6 f) (hw : Wp f) (r : Nat) : ∀ q v, Dpow 1 (r + 6 * q) f v = Dpow 1 r f v
  | 0, _ => rfl
  | q + 1, v => by
    have e : r + 6 * (q + 1) = r + 6 * q + 6 := by rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [e, pow_mod6 f hf hw]; exact pow_mul6 f hf hw r q v

theorem pow_md (f : Nat → Bool) (hf : Per6 f) (hw : Wp f) (j v : Nat) : Dpow 1 j f v = Dpow 1 (md 6 j) f v := by
  have e : j = md 6 j + 6 * dv 6 j := by
    have s := spec 6 j
    rw [Nat.add_comm]; exact s
  conv => lhs; rw [e]
  exact pow_mul6 f hf hw _ _ v

/-- **Powers from 2 on depend on the exponent mod 6.** -/
theorem pow_res (g : Nat → Bool) (hg : Per6 g) (j k : Nat) (h : md 6 j = md 6 k) (v : Nat) :
    Dpow 1 (j + 2) g v = Dpow 1 (k + 2) g v := by
  have hf : Per6 (Dpow 1 2 g) := Dpow_per 1 2 g hg
  have hw : Wp (Dpow 1 2 g) := Wp_pow g hg 0
  rw [Dpow_add 1 g j 2 v, Dpow_add 1 g k 2 v, pow_md _ hf hw j v, pow_md _ hf hw k v, h]

def cap3 (x : Nat) : Nat := cond (Nat.ble 3 x) 3 x

theorem cap3_cases (x : Nat) : (cap3 x = 3 ∧ 3 ≤ x) ∨ (cap3 x = x ∧ x < 3) := by
  cases e : Nat.ble 3 x
  · right
    refine ⟨by show cond (Nat.ble 3 x) 3 x = x; rw [e]; rfl, ?_⟩
    cases Nat.lt_or_ge x 3 with
    | inl l => exact l
    | inr g => rw [Nat.ble_eq_true_of_le g] at e; exact Bool.noConfusion e
  · left
    exact ⟨by show cond (Nat.ble 3 x) 3 x = 3; rw [e]; rfl, Nat.le_of_ble_eq_true e⟩

theorem cap3_le (x : Nat) : cap3 x ≤ x := by
  rcases cap3_cases x with ⟨e, h⟩ | ⟨e, _⟩
  · rw [e]; exact h
  · rw [e]; exact Nat.le_refl x

theorem cap3_lt (x : Nat) : cap3 x < 4 := by
  rcases cap3_cases x with ⟨e, _⟩ | ⟨e, h⟩
  · rw [e]; exact Nat.lt_succ_self 3
  · rw [e]; exact Nat.lt_succ_of_lt h

theorem cap3_zero (x : Nat) (h : cap3 x = 0) : x = 0 := by
  rcases cap3_cases x with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h; exact Nat.noConfusion h
  · rw [e] at h; exact h

theorem beq3 : Nat.beq 3 3 = true := rfl

theorem big_cap (x0 x1 x2 x3 : Nat) (h : 6 ≤ x0 + x1 + x2 + x3) : big (cap3 x0) (cap3 x1) (cap3 x2) (cap3 x3) = true := by
  show (Nat.beq (cap3 x0) 3 || Nat.beq (cap3 x1) 3 || Nat.beq (cap3 x2) 3 || Nat.beq (cap3 x3) 3 ||
    Nat.ble 6 (cap3 x0 + cap3 x1 + cap3 x2 + cap3 x3)) = true
  rcases cap3_cases x0 with ⟨e0, _⟩ | ⟨e0, l0⟩
  · rw [e0]; rfl
  rcases cap3_cases x1 with ⟨e1, _⟩ | ⟨e1, l1⟩
  · rw [e1, Bool.or_comm (Nat.beq (cap3 x0) 3)]; rfl
  rcases cap3_cases x2 with ⟨e2, _⟩ | ⟨e2, l2⟩
  · rw [e2]
    cases Nat.beq (cap3 x0) 3 <;> cases Nat.beq (cap3 x1) 3 <;> rfl
  rcases cap3_cases x3 with ⟨e3, _⟩ | ⟨e3, l3⟩
  · rw [e3]
    cases Nat.beq (cap3 x0) 3 <;> cases Nat.beq (cap3 x1) 3 <;> cases Nat.beq (cap3 x2) 3 <;> rfl
  rw [e0, e1, e2, e3, Nat.ble_eq_true_of_le h]
  cases Nat.beq x0 3 <;> cases Nat.beq x1 3 <;> cases Nat.beq x2 3 <;> cases Nat.beq x3 3 <;> rfl

end LibAccMixRes

#print axioms LibAccMixRes.zc
#print axioms LibAccMixRes.Gm_all
#print axioms LibAccMixRes.or_false_l
#print axioms LibAccMixRes.zc_f
#print axioms LibAccMixRes.Gm_mem
#print axioms LibAccMixRes.per_mul
#print axioms LibAccMixRes.per_md
#print axioms LibAccMixRes.pow_mul6
#print axioms LibAccMixRes.pow_md
#print axioms LibAccMixRes.pow_res
#print axioms LibAccMixRes.cap3
#print axioms LibAccMixRes.cap3_cases
#print axioms LibAccMixRes.cap3_le
#print axioms LibAccMixRes.cap3_lt
#print axioms LibAccMixRes.cap3_zero
#print axioms LibAccMixRes.beq3
#print axioms LibAccMixRes.big_cap
