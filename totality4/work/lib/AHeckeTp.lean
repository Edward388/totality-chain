/-
  lib/AHeckeTp.lean — T46 shared library (G2500–G2502, for agent1 T48 (the CM forms are Hecke eigenforms)):
    cop_pN        ¬ p ∣ n₀ ⇒ Cop (p^j) n₀
    aZ_pj         aZ(p^j n₀) = aZ(p^j) aZ(n₀)             (¬ p ∣ n₀)
    TpStmt        p prime ≠ d, n > 0:  aZ(p · pn) = aZ(p) aZ(pn) − p aZ(n),  and  p ∤ n ⇒ aZ(pn) = aZ(p) aZ(n)
    tp_of         the statement from multiplicativity and the Euler recursion
    td            aZ(d n) = 0
    tp7 … tp163   the six instances
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEuler

namespace LibAHeckeTp
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibARec
  LibAMult LibAEuler LibAZero

theorem cop_pN {p n0 : Nat} (hq : LibPrimePow.Prime p) (hn : ¬ p ∣ n0) (j : Nat) : Cop (pN p j) n0 := fun d h1 h2 =>
  LibPrimePow.cop_pow hq hn j d (by rw [← pN_pow]; exact h1) h2

theorem pN_pos {p : Nat} (hp : 0 < p) : ∀ j, 0 < pN p j
  | 0 => Nat.succ_pos 0
  | j + 1 => Nat.mul_pos hp (pN_pos hp j)

theorem aZ_pj (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e)
    {p n0 : Nat} (hq : LibPrimePow.Prime p) (hn : ¬ p ∣ n0) (j : Nat) :
    aZ k e (pN p j * n0) = aZ k e (pN p j) * aZ k e n0 :=
  aZ_mult k e hK hM _ _ (pN_pos (Nat.lt_trans (Nat.succ_pos 0) hq.1) j) (cop_pN hq hn j)

def TpStmt (k e : Nat) : Prop :=
  ∀ p n, LibPrimePow.Prime p → p ≠ e + 1 → 0 < n →
    aZ k e (p * (p * n)) = aZ k e p * aZ k e (p * n) - (p : Int) * aZ k e n ∧
    (¬ p ∣ n → aZ k e (p * n) = aZ k e p * aZ k e n)

/-- **The CM forms are T_p eigenforms.** -/
theorem tp_of (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e)
    (hE : EulerStmt k e) : TpStmt k e := fun p n hq hpd hn => by
  obtain ⟨m, n0, hmn, hn0⟩ := LibPrimePow.split_q hq n n (Nat.le_refl n) hn
  rw [← pN_pow] at hmn
  refine ⟨?_, fun hpn => ?_⟩
  · have e2 : p * (p * n) = pN p (m + 2) * n0 := by rw [hmn]; show _ = p * (p * pN p m) * n0; lib_nat
    have e1 : p * n = pN p (m + 1) * n0 := by rw [hmn]; show _ = p * pN p m * n0; lib_nat
    rw [e2, e1, hmn, aZ_pj k e hK hM hq hn0, aZ_pj k e hK hM hq hn0, aZ_pj k e hK hM hq hn0, hE p m hq hpd]
    generalize aZ k e p = T
    generalize aZ k e (pN p (m + 1)) = A
    generalize aZ k e (pN p m) = B
    generalize aZ k e n0 = C
    lib_int
  · have h := aZ_pj k e hK hM hq hpn 1
    rw [show pN p 1 = p from Nat.mul_one p] at h
    exact h

/-- **T_d has eigenvalue 0.** -/
theorem td (k e : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) : aZ k e ((e + 1) * n) = 0 := by
  have hd : IDv ((e + 1 : Nat) : Int) (((e + 1) * n : Nat) : Int) := ⟨(n : Int), rfl⟩
  show (aS k e _).1 = 0
  rw [a_ram k e hD hK _ hd]

theorem tp7 : TpStmt 0 6 := tp_of 0 6 rfl amult7 euler7
theorem tp11 : TpStmt 1 10 := tp_of 1 10 rfl amult11 euler11
theorem tp19 : TpStmt 3 18 := tp_of 3 18 rfl amult19 euler19
theorem tp43 : TpStmt 9 42 := tp_of 9 42 rfl amult43 euler43
theorem tp67 : TpStmt 15 66 := tp_of 15 66 rfl amult67 euler67
theorem tp163 : TpStmt 39 162 := tp_of 39 162 rfl amult163 euler163

end LibAHeckeTp

#print axioms LibAHeckeTp.cop_pN
#print axioms LibAHeckeTp.aZ_pj
#print axioms LibAHeckeTp.tp_of
#print axioms LibAHeckeTp.td
#print axioms LibAHeckeTp.tp7
#print axioms LibAHeckeTp.tp163

#print axioms LibAHeckeTp.pN_pos
#print axioms LibAHeckeTp.tp11
#print axioms LibAHeckeTp.tp19
#print axioms LibAHeckeTp.tp43
#print axioms LibAHeckeTp.tp67
