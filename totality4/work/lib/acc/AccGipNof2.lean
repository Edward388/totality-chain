/-
  lib/acc/AccGipNof2.lean — T46 shared library, P vs NP cell 5' (round 1565, route F1 base case). Two-player
  inner product has no cheap sum protocol: with the even bits as block 0 and the odd bits as block 1 (part2), no
  2-player sum protocol with numbers at most S computes gip x 1 r once S + 2 <= r (ip_noprot). Proof: on the inputs
  zz i j (bit 2 i and bit 2 j + 1 set) player 1's number on zz q q takes at most S + 1 values, so two rows i < j
  collide (php_eq); then zz i i and zz j i get the same referee input but inner products 1 and 0. With
  symlb_of_gip this gives SymLB (2 r) 1 unconditionally for r >= 4 (ip_symlb): the k = 2 base of the BNS route.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGipNof
import lib.acc.AccPhpEq
namespace LibAccGipNof2
set_option autoImplicit false
open LibAccGipW5 (gip rowA)
open LibAccNofFanin (SumProt)

def evB : Nat → Bool
  | 0 => true
  | 1 => false
  | t + 2 => evB t

def part2 (t : Nat) : Nat := cond (evB t) 0 1

theorem evB_ev : ∀ q, evB (2 * q) = true
  | 0 => rfl
  | q + 1 => evB_ev q

theorem evB_od : ∀ q, evB (2 * q + 1) = false
  | 0 => rfl
  | q + 1 => evB_od q

theorem beq_ee : ∀ q i, Nat.beq (2 * q) (2 * i) = Nat.beq q i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => beq_ee q i

theorem beq_oo : ∀ q i, Nat.beq (2 * q + 1) (2 * i + 1) = Nat.beq q i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => beq_oo q i

theorem beq_eo : ∀ q i, Nat.beq (2 * q) (2 * i + 1) = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => beq_eo q i

theorem beq_oe : ∀ q i, Nat.beq (2 * q + 1) (2 * i) = false
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => beq_oe q i

/-- bit 2 i and bit 2 j + 1. -/
def zz (i j : Nat) (t : Nat) : Bool := Nat.beq t (2 * i) || Nat.beq t (2 * j + 1)

theorem row_zz (i j q : Nat) : rowA (zz i j) 1 q 2 = (Nat.beq q i && Nat.beq q j) := by
  show ((true && zz i j (2 * q + 0)) && zz i j (2 * q + 1)) = _
  show ((true && (Nat.beq (2 * q) (2 * i) || Nat.beq (2 * q) (2 * j + 1))) &&
    (Nat.beq (2 * q + 1) (2 * i) || Nat.beq (2 * q + 1) (2 * j + 1))) = _
  rw [beq_ee, beq_eo, beq_oe, beq_oo]
  cases Nat.beq q i <;> cases Nat.beq q j <;> rfl

theorem xor_ble : ∀ i r, xor (Nat.ble (i + 1) r) (Nat.beq r i) = Nat.ble i r
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, r + 1 => xor_ble i r

theorem gip_diag (i : Nat) : ∀ r, gip (zz i i) 1 r = Nat.ble (i + 1) r
  | 0 => rfl
  | r + 1 => by
    show xor (gip (zz i i) 1 r) (rowA (zz i i) 1 r 2) = _
    rw [gip_diag i r, row_zz]
    have e : (Nat.beq r i && Nat.beq r i) = Nat.beq r i := by cases Nat.beq r i <;> rfl
    rw [e]
    exact xor_ble i r

theorem gip_off (i j : Nat) (hij : i ≠ j) : ∀ r, gip (zz i j) 1 r = false
  | 0 => rfl
  | r + 1 => by
    show xor (gip (zz i j) 1 r) (rowA (zz i j) 1 r 2) = false
    rw [gip_off i j hij r, row_zz]
    cases e1 : Nat.beq r i with
    | false => rfl
    | true =>
      cases e2 : Nat.beq r j with
      | false => rfl
      | true => exact absurd ((Nat.eq_of_beq_eq_true e1).symm.trans (Nat.eq_of_beq_eq_true e2)) hij

theorem odd_agree (i j t : Nat) (ht : part2 t ≠ 0) : zz j i t = zz i i t := by
  have hev : evB t = false := by
    cases e : evB t with
    | false => rfl
    | true => exact absurd (show part2 t = 0 by unfold part2; rw [e]; rfl) ht
  have h1 : ∀ q, Nat.beq t (2 * q) = false := fun q => by
    cases e : Nat.beq t (2 * q) with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true e, evB_ev] at hev; exact Bool.noConfusion hev
  show (Nat.beq t (2 * j) || _) = (Nat.beq t (2 * i) || _)
  rw [h1 j, h1 i]

theorem even_agree (i j t : Nat) (ht : part2 t ≠ 1) : zz j i t = zz j j t := by
  have hev : evB t = true := by
    cases e : evB t with
    | true => rfl
    | false => exact absurd (show part2 t = 1 by unfold part2; rw [e]; rfl) ht
  have h1 : ∀ q, Nat.beq t (2 * q + 1) = false := fun q => by
    cases e : Nat.beq t (2 * q + 1) with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true e, evB_od] at hev; exact Bool.noConfusion hev
  show (_ || Nat.beq t (2 * i + 1)) = (_ || Nat.beq t (2 * j + 1))
  rw [h1 i, h1 j]

/-- **ip_noprot**: two-player inner product on r >= S + 2 rows has no sum protocol with numbers at most S. -/
theorem ip_noprot (S r : Nat) (hr : S + 2 ≤ r) : ¬ SumProt part2 1 S (fun x => gip x 1 r) := fun hp =>
  match hp with
  | ⟨c, h, hsee, hle, hF⟩ =>
    match LibAccPhpEq.php_eq (S + 1) (fun q => c 1 (zz q q)) (fun q _ => Nat.lt_succ_of_le (hle 1 _)) with
    | ⟨i, j, hij, hj, hb⟩ =>
      have hir : i + 1 ≤ r := Nat.le_trans hij (Nat.le_trans hj (Nat.le_of_succ_le hr))
      have h0 : c 0 (zz j i) = c 0 (zz i i) := hsee 0 _ _ (fun t ht => odd_agree i j t ht)
      have h1 : c 1 (zz j i) = c 1 (zz j j) := hsee 1 _ _ (fun t ht => even_agree i j t ht)
      have ei : gip (zz i i) 1 r = h (0 + c 0 (zz i i) + c 1 (zz i i)) := hF (zz i i)
      have ej : gip (zz j i) 1 r = h (0 + c 0 (zz j i) + c 1 (zz j i)) := hF (zz j i)
      have ti : gip (zz i i) 1 r = true := by rw [gip_diag]; exact Nat.ble_eq_true_of_le hir
      have fj : gip (zz j i) 1 r = false := gip_off j i (fun e => Nat.lt_irrefl i (e ▸ hij)) r
      have hb' : c 1 (zz i i) = c 1 (zz j j) := hb
      have e2 : gip (zz i i) 1 r = gip (zz j i) 1 r := by rw [ei, ej, h0, h1, ← hb']
      Bool.false_ne_true ((ti.symm.trans e2).trans fj).symm

/-- **ip_symlb**: no SYM of at most one AND of fan-in 1 computes W5 reachability on 2 r layers, r >= 4. -/
theorem ip_symlb (r : Nat) (hr : 4 ≤ r) : LibAccDepRedU.SymLB ((1 + 1) * r) 1 :=
  LibAccGipNof.symlb_of_gip part2 1 r 1 (ip_noprot (2 ^ 1) r hr)

end LibAccGipNof2

#print axioms LibAccGipNof2.evB_ev
#print axioms LibAccGipNof2.evB_od
#print axioms LibAccGipNof2.beq_ee
#print axioms LibAccGipNof2.beq_oo
#print axioms LibAccGipNof2.beq_eo
#print axioms LibAccGipNof2.beq_oe
#print axioms LibAccGipNof2.row_zz
#print axioms LibAccGipNof2.xor_ble
#print axioms LibAccGipNof2.gip_diag
#print axioms LibAccGipNof2.gip_off
#print axioms LibAccGipNof2.odd_agree
#print axioms LibAccGipNof2.even_agree
#print axioms LibAccGipNof2.ip_noprot
#print axioms LibAccGipNof2.ip_symlb
