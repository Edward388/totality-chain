/-
  lib/acc/AccPairModUpper.lean — T46 shared library, P vs NP cell 5' (round 523). Matching upper bound for the depth-2
  MOD_m block-pair bound (AccPairManyMod) at m = 6: fkM B on k blocks of B bits is computed by a depth-2 MOD_6 circuit
  C2m with B*k*k bottom gates, each summing two inputs mod 6 and accepting the value 2, with a top MOD_6 sum read mod 2
  (fk_upper6). Against dep2_many (about B / log2 6 gates per block pair) this uses B per pair.
    sw_two, md2_md6, ind_and, beq2, aU, hU, fk_upper6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSymAndUpper
namespace LibAccPairModUpper
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccPairTouch (ipB)
open LibAccPairModM (bvM rowM fkM C2m)
open LibAccPairCol (xs ip_xs)
open LibAccPairSymAndUpper (xs_congr xs_blocks md2_par beq_ind blt_succ_ne xs_and xs_tail row_xs fk_xs lt_blk sI bI cI cfU dec_u)

/-- a bottom gate on two inputs i1 < i2. -/
theorem sw_two (x : Nat → Bool) (i1 i2 : Nat) (h12 : i1 < i2) : ∀ n,
    sw (fun j => ind (Nat.beq j i1 || Nat.beq j i2)) x n = ind (Nat.blt i1 n && x i1) + ind (Nat.blt i2 n && x i2)
  | 0 => rfl
  | n + 1 => by
    show sw (fun j => ind (Nat.beq j i1 || Nat.beq j i2)) x n + cond (x n) (ind (Nat.beq n i1 || Nat.beq n i2)) 0 = _
    rw [sw_two x i1 i2 h12 n]
    match Nat.lt_or_ge n i1 with
    | .inl l1 =>
      have n1 : n ≠ i1 := Nat.ne_of_lt l1
      have n2 : n ≠ i2 := Nat.ne_of_lt (Nat.lt_trans l1 h12)
      rw [LibAccMod2Affine.beq_ne n1, LibAccMod2Affine.beq_ne n2, blt_succ_ne i1 n (fun e => n1 e.symm),
        blt_succ_ne i2 n (fun e => n2 e.symm)]
      cases x n <;> rfl
    | .inr g1 =>
      match Nat.lt_or_ge i1 n with
      | .inl l1 =>
        have n1 : n ≠ i1 := fun e => Nat.lt_irrefl n (e ▸ l1)
        rw [LibAccMod2Affine.beq_ne n1, blt_succ_ne i1 n (fun e => n1 e.symm)]
        match Nat.lt_or_ge i2 n with
        | .inl l2 =>
          have n2 : n ≠ i2 := fun e => Nat.lt_irrefl n (e ▸ l2)
          rw [LibAccMod2Affine.beq_ne n2, blt_succ_ne i2 n (fun e => n2 e.symm)]
          cases x n <;> rfl
        | .inr g2 =>
          match Nat.lt_or_ge n i2 with
          | .inl l3 =>
            have n2 : n ≠ i2 := Nat.ne_of_lt l3
            rw [LibAccMod2Affine.beq_ne n2, blt_succ_ne i2 n (fun e => n2 e.symm)]
            cases x n <;> rfl
          | .inr g3 =>
            have e2 : n = i2 := Nat.le_antisymm g2 g3
            subst e2
            rw [LibMod.beq_self, LibAccPairAbsC.blt_f (Nat.le_refl n), LibAccSignQ.blt_lt (Nat.lt_succ_self n),
              LibAccSignQ.blt_lt l1]
            cases x i1 <;> cases x n <;> rfl
      | .inr g4 =>
        have e1 : n = i1 := Nat.le_antisymm g4 g1
        subst e1
        have n2 : n ≠ i2 := Nat.ne_of_lt h12
        rw [LibMod.beq_self, LibAccPairAbsC.blt_f (Nat.le_refl n), LibAccSignQ.blt_lt (Nat.lt_succ_self n),
          blt_succ_ne i2 n (fun e => n2 e.symm), LibAccPairAbsC.blt_f (Nat.le_of_lt h12)]
        cases x n <;> rfl

theorem md2_md6 (S : Nat) : md 2 (md 6 S) = md 2 S := by
  have e : md 6 S + 2 * (3 * dv 6 S) = S := by
    have h := (spec 6 S).symm
    generalize dv 6 S = q at h ⊢
    generalize md 6 S = r at h ⊢
    rw [← h]
    lib_nat
  have w := md_add_mul (by decide : 0 < 2) (md 6 S) (3 * dv 6 S)
  rw [e] at w
  exact w.symm

theorem ind_and (p q : Bool) : ind p * ind q = ind (p && q) := by cases p <;> cases q <;> rfl

theorem beq2 (p q : Bool) : Nat.beq (md 6 (ind p + ind q)) 2 = (p && q) := by cases p <;> cases q <;> rfl

def aU (B k : Nat) (u j : Nat) : Nat := ind (Nat.beq j (B * bI B k u + sI B u) || Nat.beq j (B * cI B k u + sI B u))
def hU (B k : Nat) (u v : Nat) : Nat := cfU B k u * ind (Nat.beq v 2)

/-- **Upper bound: a depth-2 MOD_6 circuit with B*k*k two-input bottom gates computes fkM B.** -/
theorem fk_upper6 (B k : Nat) (x : Nat → Bool) :
    C2m 6 (B * k) (B * (k * k)) (aU B k) (hU B k) (fun v => Nat.beq (md 2 v) 1) x = fkM B x k := by
  let G : Nat → Bool := fun u => Nat.blt (bI B k u) (cI B k u) && Nat.beq (md 6 (sw (aU B k u) x (B * k))) 2
  have e1 : gsum (fun u => hU B k u (md 6 (sw (aU B k u) x (B * k)))) (B * (k * k))
      = gsum (fun u => ind (G u)) (B * (k * k)) :=
    gsum_congr _ _ _ (fun u _ => ind_and _ _)
  show Nat.beq (md 2 (md 6 (gsum (fun u => hU B k u (md 6 (sw (aU B k u) x (B * k)))) (B * (k * k))))) 1 = fkM B x k
  rw [md2_md6, e1, md2_par, beq_ind, xs_blocks, xs_blocks, fk_xs]
  apply xs_congr
  intro c hc
  have e2 : xs (fun b => xs (fun t => G (B * (k * c + b) + t)) B) k
      = xs (fun b => Nat.blt b c && ipB (bvM B x b) (bvM B x c) B) k := by
    apply xs_congr
    intro b hb
    have e3 : xs (fun t => G (B * (k * c + b) + t)) B = xs (fun t => Nat.blt b c && (x (B * b + t) && x (B * c + t))) B := by
      apply xs_congr
      intro s hs
      have d := dec_u B k b c s hs hb
      show (Nat.blt (bI B k _) (cI B k _) && Nat.beq (md 6 (sw (aU B k _) x (B * k))) 2) = _
      rw [d.2.1, d.2.2]
      cases eb : Nat.blt b c
      · rfl
      · have hbc : b < c := Nat.le_of_ble_eq_true eb
        have p : aU B k (B * (k * c + b) + s) = fun j => ind (Nat.beq j (B * b + s) || Nat.beq j (B * c + s)) := by
          show (fun j => ind (Nat.beq j (B * bI B k _ + sI B _) || Nat.beq j (B * cI B k _ + sI B _))) = _
          rw [d.1, d.2.1, d.2.2]
        have i12 : B * b + s < B * c + s := Nat.lt_of_lt_of_le (lt_blk B c b s hs hbc) (Nat.le_add_right _ _)
        rw [p, sw_two x _ _ i12, LibAccSignQ.blt_lt (lt_blk B k b s hs hb), LibAccSignQ.blt_lt (lt_blk B k c s hs hc),
          Bool.true_and, Bool.true_and, beq2]
        rfl
    rw [e3, xs_and, ← ip_xs]
    rfl
  rw [e2]
  obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hc)
  rw [← hd, xs_tail _ c (fun b hb => by
    show (Nat.blt b c && _) = false
    rw [LibAccPairAbsC.blt_f hb]; rfl), row_xs B x c c (Nat.le_refl c)]

end LibAccPairModUpper

#print axioms LibAccPairModUpper.sw_two
#print axioms LibAccPairModUpper.md2_md6
#print axioms LibAccPairModUpper.ind_and
#print axioms LibAccPairModUpper.beq2
#print axioms LibAccPairModUpper.fk_upper6
