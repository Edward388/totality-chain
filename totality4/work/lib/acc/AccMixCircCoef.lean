/-
  lib/acc/AccMixCircCoef.lean — T46 shared library, P vs NP cell 5' (round 825, W65' bridge). **Circuit coefficients
  as a cluster value.** For a MOD_2-of-MOD_6 circuit y -> xor over gates g < r of h_g((sum_j a_g j y_j) mod 6) on
  [0, n), a duplicate-free list L of positions below n, and a marking cp of gates such that every marked gate has
  weights in {1, 2, 4, 5} on L and every unmarked gate has a zero weight on L, the coefficient of x_L at the all-false
  point is the cluster value xk of the marked gates (h_g o mod 6) and constant-false unmarked gates at the type-count
  point of L (circ_coef; gate_kap, gate_zero, cnt_lsum). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Coef
namespace LibAccMixCircCoef
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccFacetList (memB nd subXL subXL_xs)
open LibAccSubXorTop (xsF)
open LibAccMixCoef (DL subXL_gate aOff)
open LibAccMixDiff (cntW)
open LibAccMixWindow (kap pow_false)
open LibAccMixCluVanish (C4 xk kq)
open LibAccZsList (lsum)
open LibAccMixCluSplit (ptL)
open LibAccMixDLKap (DL_zero DL_kap per6_md)
open LibAccB2Coef (sw_x0)

theorem mem_map_ex (a : Nat → Nat) {x : Nat} : ∀ L : List Nat, x ∈ L.map a → ∃ j, j ∈ L ∧ a j = x
  | [], h => by cases h
  | j :: L, h => by
    cases h with
    | head => exact ⟨j, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, he⟩ := mem_map_ex a L h'
      exact ⟨i, List.Mem.tail _ hi, he⟩

theorem mem_map_of (a : Nat → Nat) {j : Nat} : ∀ L : List Nat, j ∈ L → a j ∈ L.map a
  | [], h => by cases h
  | i :: L, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_of a L h')

theorem cnt_lsum (a : Nat → Nat) (val : Nat → Nat → Nat) (w m : Nat) (hv : ∀ e, val e m = cond (Nat.beq (a e) w) 1 0) :
    ∀ L : List Nat, cntW w (L.map a) = lsum val m L
  | [] => rfl
  | e :: L => by
    show cond (Nat.beq (a e) w) 1 0 + cntW w (L.map a) = val e m + lsum val m L
    rw [hv e, cnt_lsum a val w m hv L]

/-- **A gate with weights in {1, 2, 4, 5} on L: its coefficient is kap of the weight counts.** -/
theorem gate_kap (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (L : List Nat) (hnd : nd L = true)
    (hlt : ∀ j, memB L j = true → j < n) (hw : ∀ j, j ∈ L → a j = 1 ∨ a j = 2 ∨ a j = 4 ∨ a j = 5) :
    subXL L (fun y => h (md 6 (sw a y n))) (fun _ => false) =
      kap (fun v => h (md 6 v)) (cntW 1 (L.map a)) (cntW 2 (L.map a)) (cntW 4 (L.map a)) (cntW 5 (L.map a)) := by
  rw [subXL_gate h a n L hnd hlt, sw_x0]
  exact DL_kap _ (per6_md h) _ (fun x hx => by
    obtain ⟨j, hj, he⟩ := mem_map_ex a L hx
    rw [← he]; exact hw j hj)

/-- **A gate with a zero weight on L has coefficient false.** -/
theorem gate_zero (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (L : List Nat) (hnd : nd L = true)
    (hlt : ∀ j, memB L j = true → j < n) (j : Nat) (hj : j ∈ L) (h0 : a j = 0) :
    subXL L (fun y => h (md 6 (sw a y n))) (fun _ => false) = false := by
  rw [subXL_gate h a n L hnd hlt]
  have m := mem_map_of a L hj
  rw [h0] at m
  exact DL_zero _ _ m _

theorem xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl

/-- **Circuit coefficient as a cluster value.** -/
theorem circ_coef (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (n : Nat) (L : List Nat) (hnd : nd L = true)
    (hlt : ∀ j, memB L j = true → j < n) (cp : Nat → Bool) (val : Nat → Nat → Nat)
    (hv : ∀ i e, val e (4 * i) = cond (Nat.beq (a i e) 1) 1 0 ∧ val e (4 * i + 1) = cond (Nat.beq (a i e) 2) 1 0 ∧
      val e (4 * i + 2) = cond (Nat.beq (a i e) 4) 1 0 ∧ val e (4 * i + 3) = cond (Nat.beq (a i e) 5) 1 0) :
    ∀ r, (∀ i, i < r → cp i = true → ∀ j, j ∈ L → a i j = 1 ∨ a i j = 2 ∨ a i j = 4 ∨ a i j = 5) →
      (∀ i, i < r → cp i = false → ∃ j, j ∈ L ∧ a i j = 0) →
      xsF (fun g _ => subXL L (fun y => h g (md 6 (sw (a g) y n))) (fun _ => false)) r (fun _ => false) =
        xk (fun i => cond (cp i) (fun v => h i (md 6 v)) (fun _ => false)) r (fun i => ptL val L i)
  | 0, _, _ => rfl
  | r + 1, h1, h2 => by
    have ih := circ_coef h a n L hnd hlt cp val hv r (fun i hi => h1 i (Nat.lt_succ_of_lt hi))
      (fun i hi => h2 i (Nat.lt_succ_of_lt hi))
    show xor (xsF _ r _) (subXL L (fun y => h r (md 6 (sw (a r) y n))) (fun _ => false)) =
      xor (kq (cond (cp r) (fun v => h r (md 6 v)) (fun _ => false)) (ptL val L r)) (xk _ r _)
    rw [ih, xor_comm']
    congr
    cases hc : cp r
    · obtain ⟨j, hj, h0⟩ := h2 r (Nat.lt_succ_self r) hc
      rw [gate_zero (h r) (a r) n L hnd hlt j hj h0]
      show false = kap (fun _ => false) _ _ _ _
      exact (pow_false (fun _ => false) (fun _ => rfl) _ _).symm
    · rw [gate_kap (h r) (a r) n L hnd hlt (h1 r (Nat.lt_succ_self r) hc)]
      show _ = kap (fun v => h r (md 6 v)) (lsum val (4 * r) L) (lsum val (4 * r + 1) L) (lsum val (4 * r + 2) L)
        (lsum val (4 * r + 3) L)
      rw [cnt_lsum (a r) val 1 (4 * r) (fun e => (hv r e).1) L,
        cnt_lsum (a r) val 2 (4 * r + 1) (fun e => (hv r e).2.1) L,
        cnt_lsum (a r) val 4 (4 * r + 2) (fun e => (hv r e).2.2.1) L,
        cnt_lsum (a r) val 5 (4 * r + 3) (fun e => (hv r e).2.2.2) L]

end LibAccMixCircCoef

#print axioms LibAccMixCircCoef.mem_map_ex
#print axioms LibAccMixCircCoef.mem_map_of
#print axioms LibAccMixCircCoef.cnt_lsum
#print axioms LibAccMixCircCoef.gate_kap
#print axioms LibAccMixCircCoef.gate_zero
#print axioms LibAccMixCircCoef.xor_comm'
#print axioms LibAccMixCircCoef.circ_coef
