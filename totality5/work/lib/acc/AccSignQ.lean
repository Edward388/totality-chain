import lib.acc.AccSumQ
import lib.acc.AccSignDag
/-
  lib/acc/AccSignQ.lean — T46 shared library, P vs NP cell 5' (round 361, wall W58: MOD_q targets).
  One segment and spare ones. For any q = Q + 1 with 6 ≢ 0 (mod q): take two masks m1, m2 on the first L bits with
  equal form sums mod 6 and counts different mod q (AccSumQ.two_masks), and c ≤ Q spare bits after the segment set to
  1 so that the count of x0 = (m2 ∖ m1, spare) is ≡ 0 (mod q). Then x0 and x1 = (m1 ∖ m2, spare) have equal forms
  mod 6 but |x1| ≢ 0 (mod q). Hence (lin_genQ) no output determined by s forms mod 6 computes MOD_q on n ≥ L + Q
  bits when 6^L 6^s < 7^L, and (dag_linQ) a MOD_6 circuit of any depth with s gates computing MOD_q on n bits has
  n < 12 (s + 1) + q − 1.
    sw_add, blt_lt, blt_ge, cnt_lo, cnt_spare, lin_genQ, dag_linQ
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignQ
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccSumMask (sumM cntM)
open LibAccSegSum (sw_coef vl len_vl nthB sumM_sw cntM_sw sw4id bal6)
open LibAccGenBlocks (add6)
open LibAccDagFan (DG vecD ComputesDag)
open LibAccSignDag (vec_eq)
open LibAccSignLinN (key12)

theorem sw_add (a : Nat → Nat) (x : Nat → Bool) (L : Nat) : ∀ e,
    sw a x (L + e) = sw a x L + sw (fun t => a (L + t)) (fun t => x (L + t)) e
  | 0 => rfl
  | e + 1 => by
    show sw a x (L + e) + cond (x (L + e)) (a (L + e)) 0
      = sw a x L + (sw (fun t => a (L + t)) (fun t => x (L + t)) e + cond (x (L + e)) (a (L + e)) 0)
    rw [sw_add a x L e, Nat.add_assoc]

theorem blt_lt {t L : Nat} (h : t < L) : Nat.blt t L = true := Nat.ble_eq_true_of_le h

theorem blt_ge (L t : Nat) : Nat.blt (L + t) L = false := by
  cases q : Nat.blt (L + t) L
  · rfl
  · have h : L + t + 1 ≤ L := Nat.le_of_ble_eq_true q
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right L t)) h) (Nat.lt_irrefl L)

theorem cnt_lo (L c : Nat) : ∀ e, e ≤ c → sw (fun _ => 1) (fun t => cond (Nat.ble (L + c) (L + t)) false true) e = e
  | 0, _ => rfl
  | e + 1, h => by
    show sw (fun _ => 1) (fun t => cond (Nat.ble (L + c) (L + t)) false true) e
      + cond (cond (Nat.ble (L + c) (L + e)) false true) 1 0 = e + 1
    rw [cnt_lo L c e (Nat.le_of_succ_le h)]
    cases q : Nat.ble (L + c) (L + e)
    · rfl
    · have h1 : L + c ≤ L + e := Nat.le_of_ble_eq_true q
      exact absurd (Nat.lt_of_le_of_lt h1 (Nat.add_lt_add_left h L)) (Nat.lt_irrefl _)

theorem cnt_spare (L c : Nat) : ∀ k, sw (fun _ => 1) (fun t => cond (Nat.ble (L + c) (L + t)) false true) (c + k) = c
  | 0 => cnt_lo L c c (Nat.le_refl c)
  | k + 1 => by
    show sw (fun _ => 1) (fun t => cond (Nat.ble (L + c) (L + t)) false true) (c + k)
      + cond (cond (Nat.ble (L + c) (L + (c + k))) false true) 1 0 = c
    rw [cnt_spare L c k, Nat.ble_eq_true_of_le (show L + c ≤ L + (c + k) by rw [← Nat.add_assoc]; exact Nat.le_add_right _ k)]
    rfl

/-- **No output determined by s forms mod 6 computes MOD_q on n ≥ L + Q bits, 6^L 6^s < 7^L, q = Q + 1 ∤ 6.** -/
theorem lin_genQ (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (s : Nat) (A : Nat → Nat → Nat) (L n : Nat)
    (hL : 6 ^ L * 6 ^ s < 7 ^ L) (hn : L + Q ≤ n)
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hinv : ∀ x y, (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  have hq : 0 < Q + 1 := Nat.succ_pos Q
  have hL' : 6 ^ (vl s A 0 L).length * 6 ^ s < 7 ^ (vl s A 0 L).length := by rw [len_vl]; exact hL
  match LibAccSumQ.two_masks Q h6 s (vl s A 0 L) hL', Nat.le.dest hn with
  | ⟨m1, m2, l1', l2', hs, hc⟩, ⟨k, hk⟩ =>
    have l1 : m1.length = L := l1'.trans (len_vl s A L 0)
    have l2 : m2.length = L := l2'.trans (len_vl s A L 0)
    -- P = |m2 ∖ m1|, N = |m1 ∖ m2| on the segment
    have hc' := hc
    rw [cntM_sw L m1 l1, cntM_sw L m2 l2] at hc'
    have e4 := sw4id (fun _ => 1) (fun t => nthB m1 t) (fun t => nthB m2 t) L
    generalize hP : sw (fun _ => 1) (fun t => nthB m2 t && !nthB m1 t) L = P at e4
    generalize hN : sw (fun _ => 1) (fun t => nthB m1 t && !nthB m2 t) L = N at e4
    -- spare ones
    have hcl : md (Q + 1) (Q * P) ≤ Q := Nat.le_of_lt_succ (md_lt hq _)
    match Nat.le.dest hcl with
    | ⟨k2, hk2⟩ =>
      have hn' : n = L + (md (Q + 1) (Q * P) + (k2 + k)) := by
        rw [← hk, show L + Q + k = L + (md (Q + 1) (Q * P) + k2) + k by rw [hk2]]; lib_nat
      -- the two points
      have key : ∀ (b : Nat → Bool) (a : Nat → Nat), sw a (fun j => cond (Nat.blt j L) (b j) (cond (Nat.ble (L + md (Q + 1) (Q * P)) j) false true)) n
            = sw a b L + sw (fun t => a (L + t)) (fun t => cond (Nat.ble (L + md (Q + 1) (Q * P)) (L + t)) false true)
                (md (Q + 1) (Q * P) + (k2 + k)) := by
        intro b a
        rw [hn', sw_add,
          sw_congr a (fun j => cond (Nat.blt j L) (b j) (cond (Nat.ble (L + md (Q + 1) (Q * P)) j) false true)) b L
            (fun t ht => by show cond (Nat.blt t L) (b t) _ = b t; rw [blt_lt ht]; rfl),
          sw_congr (fun t => a (L + t))
            (fun t => cond (Nat.blt (L + t) L) (b (L + t)) (cond (Nat.ble (L + md (Q + 1) (Q * P)) (L + t)) false true))
            (fun t => cond (Nat.ble (L + md (Q + 1) (Q * P)) (L + t)) false true) _
            (fun t _ => by show cond (Nat.blt (L + t) L) _ _ = _; rw [blt_ge]; rfl)]
      have f0 := key (fun t => nthB m2 t && !nthB m1 t)
      have f1 := key (fun t => nthB m1 t && !nthB m2 t)
      have h01 := hinv (fun j => cond (Nat.blt j L) (nthB m2 j && !nthB m1 j)
          (cond (Nat.ble (L + md (Q + 1) (Q * P)) j) false true))
        (fun j => cond (Nat.blt j L) (nthB m1 j && !nthB m2 j) (cond (Nat.ble (L + md (Q + 1) (Q * P)) j) false true))
        (fun i hi => by
          rw [f0 (A i), f1 (A i)]
          apply add6 _ _ _ _ _ rfl
          have s6 := hs i hi
          rw [sumM_sw s A i hi L 0 m1 l1, sumM_sw s A i hi L 0 m2 l2] at s6
          have b := bal6 _ _ _ L s6
          rw [sw_coef (fun t => A i (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add]),
            sw_coef (fun t => A i (0 + t)) (A i) _ L (fun t _ => by rw [Nat.zero_add])] at b
          exact b)
      rw [hcomp, hcomp, f0 (fun _ => 1), f1 (fun _ => 1), hP, hN] at h01
      rw [show sw (fun t => (fun _ => 1) (L + t)) (fun t => cond (Nat.ble (L + md (Q + 1) (Q * P)) (L + t)) false true)
          (md (Q + 1) (Q * P) + (k2 + k)) = md (Q + 1) (Q * P) from cnt_spare L _ (k2 + k)] at h01
      have z0 : md (Q + 1) (P + md (Q + 1) (Q * P)) = 0 := by
        rw [md_add_r hq, show P + Q * P = 0 + (Q + 1) * P by lib_nat, md_add_mul hq]
        exact md_of_lt hq hq
      rw [z0] at h01
      have nz : md (Q + 1) (N + md (Q + 1) (Q * P)) ≠ 0 := by
        intro z
        apply hc'
        have e5 : sw (fun _ => 1) (fun t => nthB m1 t) L + (P + md (Q + 1) (Q * P))
            = (N + md (Q + 1) (Q * P)) + sw (fun _ => 1) (fun t => nthB m2 t) L := by
          generalize sw (fun _ => 1) (fun t => nthB m1 t) L = C1 at e4 ⊢
          generalize sw (fun _ => 1) (fun t => nthB m2 t) L = C2 at e4 ⊢
          generalize md (Q + 1) (Q * P) = c
          rw [show C1 + (P + c) = (C1 + P) + c by lib_nat, e4]; lib_nat
        calc md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L)
            = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L + md (Q + 1) (P + md (Q + 1) (Q * P))) := by
              rw [z0]; rfl
          _ = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m1 t) L + (P + md (Q + 1) (Q * P))) := md_add_r hq _ _
          _ = md (Q + 1) ((N + md (Q + 1) (Q * P)) + sw (fun _ => 1) (fun t => nthB m2 t) L) := by rw [e5]
          _ = md (Q + 1) (md (Q + 1) (N + md (Q + 1) (Q * P)) + sw (fun _ => 1) (fun t => nthB m2 t) L) :=
              (md_add_l hq _ _).symm
          _ = md (Q + 1) (sw (fun _ => 1) (fun t => nthB m2 t) L) := by rw [z, Nat.zero_add]
      cases q : Nat.beq (md (Q + 1) (N + md (Q + 1) (Q * P))) 0
      · rw [q] at h01; exact absurd h01 (by decide)
      · exact nz (beq_true q)

/-- MOD_q computed by a MOD_6 DAG circuit. -/
def ComputesDagQ (Q n : Nat) (C : Nat → DG) (s o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecD n x C s o = cond (Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) 1 0

/-- **A MOD_6 circuit of any depth with s gates computing MOD_q (q = Q + 1, 6 ≢ 0 mod q) on n bits has
  n < 12 (s + 1) + Q.** -/
theorem dag_linQ (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n : Nat) (C : Nat → DG) (s o : Nat)
    (hc : ComputesDagQ Q n C s o) : n < 12 * (s + 1) + Q := by
  match Nat.lt_or_ge n (12 * (s + 1) + Q) with
  | .inl h => exact h
  | .inr h =>
    exfalso
    apply lin_genQ Q h6 s (fun i => (C i).1) (12 * (s + 1)) n (key12 s) h
      (fun x => Nat.beq (vecD n x C s o) 1)
    · intro x
      show Nat.beq (vecD n x C s o) 1 = _
      rw [hc x]
      cases Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0 <;> rfl
    · intro x y hxy
      show Nat.beq (vecD n x C s o) 1 = Nat.beq (vecD n y C s o) 1
      rw [vec_eq n x y C s hxy s (Nat.le_refl s) o]

end LibAccSignQ

#print axioms LibAccSignQ.sw_add
#print axioms LibAccSignQ.blt_lt
#print axioms LibAccSignQ.blt_ge
#print axioms LibAccSignQ.cnt_lo
#print axioms LibAccSignQ.cnt_spare
#print axioms LibAccSignQ.lin_genQ
#print axioms LibAccSignQ.dag_linQ
