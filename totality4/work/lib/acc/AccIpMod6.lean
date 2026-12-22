/-
  lib/acc/AccIpMod6.lean — T46 shared library, P vs NP cell 5' (round 298, W37 tool (i) verdict = wall W47). The inner
  product IP_m = Σ_i a_i b_i (mod 2) of m pairs has a depth-2 MOD_6 formula with m + 1 bottom gates: the top MOD_6 gate
  with coefficient 3 on every gate reads its input modulo 2; a MOD_6 gate on a pair (a, b) is [a + b ≢ 0 mod 6] = a ∨ b,
  and a ∨ b + a + b = a·b + 2(a ∨ b), so Σ_i (a_i ∨ b_i) + [Σ_i (a_i + b_i) odd] ≡ Σ_i a_i b_i (mod 2) (ip_mod6).
  Hence IP (and targets that contain IP under projections) cannot give depth-2 MOD_6 size lower bounds.
    nb, orG, cntP, andP, orS, pair_id, sum_id, i3_nz, ip_mod6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod9

namespace LibAccIpMod6
open LibMod LibAccMod9

def nb : Bool → Nat
  | false => 0
  | true => 1

/-- the MOD_6 gate on a pair. -/
def orG (a b : Bool) : Nat := nb (nzN (md 6 (nb a + nb b)))

/-- Σ (a_i + b_i), Σ a_i b_i, Σ MOD_6(a_i, b_i). -/
def cntP : List (Bool × Bool) → Nat
  | [] => 0
  | (a, b) :: ps => nb a + nb b + cntP ps

def andP : List (Bool × Bool) → Nat
  | [] => 0
  | (a, b) :: ps => nb a * nb b + andP ps

def orS : List (Bool × Bool) → Nat
  | [] => 0
  | (a, b) :: ps => orG a b + orS ps

theorem pair_id (a b : Bool) : orG a b + (nb a + nb b) = nb a * nb b + 2 * orG a b := by
  cases a <;> cases b <;> rfl

theorem sum_id : ∀ ps : List (Bool × Bool), orS ps + cntP ps = andP ps + 2 * orS ps
  | [] => rfl
  | (a, b) :: ps => by
    have ih := sum_id ps
    have p := pair_id a b
    show orG a b + orS ps + (nb a + nb b + cntP ps) = nb a * nb b + andP ps + 2 * (orG a b + orS ps)
    generalize orS ps = O at ih ⊢
    generalize cntP ps = C at ih ⊢
    generalize andP ps = A at ih ⊢
    generalize orG a b = g at p ⊢
    generalize nb a + nb b = s at p ⊢
    generalize nb a * nb b = t at p ⊢
    have e1 : g + O + (s + C) = (g + s) + (O + C) := by lib_nat
    rw [e1, p, ih]; lib_nat

theorem i3_nz (r : Nat) (h : r < 2) : nb (nzN r) = r :=
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)

/-- **IP_m by m + 1 MOD_6 bottom gates: Σ MOD_6(pair) + MOD_2(all) ≡ Σ a_i b_i (mod 2).** -/
theorem ip_mod6 (ps : List (Bool × Bool)) : md 2 (orS ps + nb (nzN (md 2 (cntP ps)))) = md 2 (andP ps) := by
  rw [i3_nz _ (md_lt (by decide : 0 < 2) _), md_add_r (by decide : 0 < 2), sum_id, md_add_mul (by decide : 0 < 2)]

end LibAccIpMod6

#print axioms LibAccIpMod6.pair_id
#print axioms LibAccIpMod6.sum_id
#print axioms LibAccIpMod6.i3_nz
#print axioms LibAccIpMod6.ip_mod6
