/-
  lib/acc/AccCtrK.lean — T46 shared library, P vs NP cell 5' (round 973, W66deg D4). **Bit j of the count is a
  Sigma_3-SAT instance.** bk_succ: adding one flips bit i exactly when the carry cy i c into it is set, and
  cy_and: cy (i+1) c = cy i c && bk i c. ctrK j n is a (j+1)-bit ripple counter CNF: per input p and bit i, two g3
  gadgets fix the new bit (bt i (p+1) = bt i p xor cv i p) and the next carry (cv (i+1) p = bt i p && cv i p), the
  carry into bit 0 being the input itself; unit clauses clear the counter and the last clause asks bit j at the end.
  sig3_bk: Sig3True (unitX x n ++ ctrK j n) <-> bk j (cX x n) = true (soundness ctrK_sound by induction over inputs
  and bits, completeness with the intended values cZK). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBkNz
import lib.acc.AccB2Sig3
namespace LibAccCtrK
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT unitX unit_fix cnf_app)
open LibAccSig3Bin (Sig3True comb)
open LibAccB2Cnf (cX g3 g3_eq cnf_app_eq xor_eq lit_t lit_f)

open LibAccBkNz (bk half)
open LibAccB2Cnf (par par_succ)

/-- carry into bit i when one is added to c. -/
def cy : Nat → Nat → Bool
  | 0, _ => true
  | i + 1, c => par c && cy i (half c)

theorem half_succ : ∀ c, half (c + 1) = half c + cond (par c) 1 0
  | 0 => rfl
  | 1 => rfl
  | c + 2 => by
    show half (c + 1) + 1 = half c + 1 + cond (par c) 1 0
    rw [half_succ c]
    generalize half c = h; cases par c <;> rfl

theorem bk_succ : ∀ (i c : Nat), bk i (c + 1) = xor (bk i c) (cy i c)
  | 0, c => by
    show par (c + 1) = xor (par c) true
    rw [par_succ, Bool.xor_true]
  | i + 1, c => by
    show bk i (half (c + 1)) = xor (bk i (half c)) (par c && cy i (half c))
    rw [half_succ]
    cases par c
    · show bk i (half c + 0) = xor (bk i (half c)) false
      rw [Nat.add_zero, Bool.xor_false]
    · show bk i (half c + 1) = xor (bk i (half c)) (true && cy i (half c))
      rw [bk_succ i (half c), Bool.true_and]

theorem cy_and : ∀ (i c : Nat), cy (i + 1) c = (cy i c && bk i c)
  | 0, c => by show (par c && true) = (true && par c); cases par c <;> rfl
  | i + 1, c => by
    show (par c && cy (i + 1) (half c)) = ((par c && cy i (half c)) && bk i (half c))
    rw [cy_and i (half c), Bool.and_assoc]

theorem bk_zero : ∀ i, bk i 0 = false
  | 0 => rfl
  | i + 1 => bk_zero i

theorem bk_add (i c : Nat) (b : Bool) : bk i (c + cond b 1 0) = xor (bk i c) (b && cy i c) := by
  cases b
  · show bk i c = xor (bk i c) false; rw [Bool.xor_false]
  · show bk i (c + 1) = xor (bk i c) (true && cy i c); rw [bk_succ, Bool.true_and]

/-- variable of bit i, and of the carry into bit i (the carry into bit 0 is the input). -/
def bt (i j : Nat) : Nat × Nat := (i + i + 2, j)
def cv : Nat → Nat → Nat × Nat
  | 0, j => (0, j)
  | i + 1, j => (i + i + 3, j)

def fa2 (u _v w : Bool) : Bool := xor u w
def fd2 (u _v w : Bool) : Bool := u && w

def gi (i j : Nat) : List (List Lit) :=
  g3 fa2 (bt i j) (bt i j) (cv i j) (bt i (j + 1)) ++ g3 fd2 (bt i j) (bt i j) (cv i j) (cv (i + 1) j)

def lay : Nat → Nat → List (List Lit)
  | 0, _ => []
  | i + 1, j => lay i j ++ gi i j

def stepsK (k : Nat) : Nat → List (List Lit)
  | 0 => []
  | j + 1 => stepsK k j ++ lay k j

def initK : Nat → List (List Lit)
  | 0 => []
  | i + 1 => initK i ++ [[(false, bt i 0)]]

/-- the k-bit counter; accepts when bit (k - 1) = bit j of the count is 1 (k = j + 1). -/
def ctrK (j n : Nat) : List (List Lit) := initK (j + 1) ++ (stepsK (j + 1) n ++ [[(true, bt j n)]])

theorem lay_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (j k : Nat) (hx : α (0, j) = x j)
    (hb : ∀ i, i < k → α (bt i j) = bk i (cX x j)) :
    ∀ k', k' ≤ k → cnfT α (lay k' j) = true →
      (∀ i, i < k' → α (bt i (j + 1)) = bk i (cX x (j + 1))) ∧ α (cv k' j) = (x j && cy k' (cX x j))
  | 0, _, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), by show α (0, j) = (x j && true); rw [hx, Bool.and_true]⟩
  | k' + 1, hk, h => by
    have hs : cnfT α (lay k' j ++ gi k' j) = true := h
    obtain ⟨hl, hg⟩ := cnf_app α _ _ hs
    obtain ⟨ha, hd⟩ := cnf_app α _ _ hg
    obtain ⟨ih1, ih2⟩ := lay_sound α x j k hx hb k' (Nat.le_of_succ_le hk) hl
    rw [g3_eq] at ha hd
    have bk' := hb k' (Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk)
    refine ⟨fun i hi => ?_, (xor_eq hd).trans ?_⟩
    · match Nat.lt_or_ge i k' with
      | .inl hl => exact ih1 i hl
      | .inr hg =>
        have e : i = k' := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e]
        refine (xor_eq ha).trans ?_
        show xor (α (bt k' j)) (α (cv k' j)) = bk k' (cX x j + cond (x j) 1 0)
        rw [bk', ih2, bk_add]
    · show (α (bt k' j) && α (cv k' j)) = (x j && cy (k' + 1) (cX x j))
      rw [bk', ih2, cy_and]
      cases x j <;> cases cy k' (cX x j) <;> cases bk k' (cX x j) <;> rfl

theorem steps_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (k : Nat) (h0 : ∀ i, i < k → α (bt i 0) = false) :
    ∀ n, (∀ p, p < n → α (0, p) = x p) → cnfT α (stepsK k n) = true → ∀ i, i < k → α (bt i n) = bk i (cX x n)
  | 0, _, _, i, hi => by rw [h0 i hi]; exact (bk_zero i).symm
  | n + 1, hx, h, i, hi => by
    have hs : cnfT α (stepsK k n ++ lay k n) = true := h
    obtain ⟨hj, hl⟩ := cnf_app α _ _ hs
    have ih := steps_sound α x k h0 n (fun p hp => hx p (Nat.lt_succ_of_lt hp)) hj
    exact (lay_sound α x n k (hx n (Nat.lt_succ_self n)) ih k (Nat.le_refl k) hl).1 i hi

theorem init_sound (α : Nat × Nat → Bool) : ∀ k, cnfT α (initK k) = true → ∀ i, i < k → α (bt i 0) = false
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    have hs : cnfT α (initK k ++ [[(false, bt k 0)]]) = true := h
    obtain ⟨h1, h2⟩ := cnf_app α _ _ hs
    match Nat.lt_or_ge i k with
    | .inl hl => exact init_sound α k h1 i hl
    | .inr hg =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      rw [e]
      have h2' : (clT α [(false, bt k 0)] && true) = true := h2
      exact lit_f (by cases e2 : clT α [(false, bt k 0)] with
        | true => rfl
        | false => rw [e2] at h2'; exact Bool.noConfusion h2')

/-- **Soundness.** -/
theorem ctrK_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (j n : Nat) (h : cnfT α (unitX x n ++ ctrK j n) = true) :
    bk j (cX x n) = true := by
  obtain ⟨hu, hc⟩ := cnf_app α _ _ h
  have hx := unit_fix α x n hu
  obtain ⟨hi, hr⟩ := cnf_app α _ _ hc
  obtain ⟨hs, hl⟩ := cnf_app α _ _ hr
  have hl' : (clT α [(true, bt j n)] && true) = true := hl
  have hb : α (bt j n) = true := lit_t (by cases e : clT α [(true, bt j n)] with
    | true => rfl
    | false => rw [e] at hl'; exact Bool.noConfusion hl')
  rw [← steps_sound α x (j + 1) (init_sound α (j + 1) hi) n hx hs j (Nat.lt_succ_self j)]; exact hb

theorem par_dbl : ∀ i, par (i + i) = false
  | 0 => rfl
  | i + 1 => by
    have e : i + 1 + (i + 1) = (i + i) + 2 := by lib_nat
    rw [e]; exact par_dbl i

theorem half_dbl (i : Nat) : half (i + i) = i := by
  have h := LibAccBkNz.half_add2 0 i
  rw [Nat.zero_add] at h; rw [h]; exact Nat.zero_add i

theorem half_dbl1 (i : Nat) : half (i + i + 1) = i := by
  rw [half_succ, half_dbl, par_dbl]; rfl

theorem par_dbl1 (i : Nat) : par (i + i + 1) = true := by rw [par_succ, par_dbl]; rfl

/-- the intended values of the counter variables (tags 2 and up, shifted by 2 as in comb). -/
def cZK (x : Nat → Bool) (v : Nat × Nat) : Bool :=
  cond (par v.1) (x v.2 && cy (half v.1 + 1) (cX x v.2)) (bk (half v.1) (cX x v.2))

theorem lay_any (α : Nat × Nat → Bool) (x : Nat → Bool) (j : Nat) (h0 : α (0, j) = x j)
    (hB : ∀ i t, α (bt i t) = bk i (cX x t)) (hC : ∀ i, α (cv (i + 1) j) = (x j && cy (i + 1) (cX x j))) :
    ∀ k, cnfT α (lay k j) = true
  | 0 => rfl
  | k + 1 => by
    show cnfT α (lay k j ++ gi k j) = true
    unfold gi
    have hcv : α (cv k j) = (x j && cy k (cX x j)) := by
      cases k with
      | zero => show α (0, j) = (x j && true); rw [h0, Bool.and_true]
      | succ k => exact hC k
    rw [cnf_app_eq, cnf_app_eq, g3_eq, g3_eq, lay_any α x j h0 hB hC k, hB, hB, hcv, hC]
    show (true && ((!(xor (bk k (cX x (j + 1))) (xor (bk k (cX x j)) (x j && cy k (cX x j)))))
      && (!(xor (x j && cy (k + 1) (cX x j)) (bk k (cX x j) && (x j && cy k (cX x j))))))) = true
    have e1 : bk k (cX x (j + 1)) = xor (bk k (cX x j)) (x j && cy k (cX x j)) := bk_add k (cX x j) (x j)
    rw [e1, cy_and]
    cases x j <;> cases cy k (cX x j) <;> cases bk k (cX x j) <;> rfl

theorem steps_any (α : Nat × Nat → Bool) (x : Nat → Bool) (k : Nat) (h0 : ∀ j, α (0, j) = x j)
    (hB : ∀ i t, α (bt i t) = bk i (cX x t)) (hC : ∀ i j, α (cv (i + 1) j) = (x j && cy (i + 1) (cX x j))) :
    ∀ n, cnfT α (stepsK k n) = true
  | 0 => rfl
  | n + 1 => by
    show cnfT α (stepsK k n ++ lay k n) = true
    rw [cnf_app_eq, steps_any α x k h0 hB hC n, lay_any α x n (h0 n) hB (hC · n) k]; rfl

theorem init_any (α : Nat × Nat → Bool) (x : Nat → Bool) (hB : ∀ i t, α (bt i t) = bk i (cX x t)) :
    ∀ k, cnfT α (initK k) = true
  | 0 => rfl
  | k + 1 => by
    show cnfT α (initK k ++ [[(false, bt k 0)]]) = true
    rw [cnf_app_eq, init_any α x hB k]
    show (true && (((!α (bt k 0)) || false) && true)) = true
    rw [hB]; show (true && (((!bk k 0) || false) && true)) = true
    rw [bk_zero]; rfl

/-- **Bit j of the count is a Sigma_3-SAT instance with X fixed by unit clauses.** -/
theorem sig3_bk (x : Nat → Bool) (j n : Nat) : Sig3True (unitX x n ++ ctrK j n) ↔ bk j (cX x n) = true :=
  ⟨fun ⟨_, h⟩ => by
    obtain ⟨c, hc⟩ := h (fun _ => false)
    exact ctrK_sound _ x j n hc,
   fun hb => ⟨x, fun b => ⟨cZK x, by
    let α := comb x b (cZK x)
    have h0 : ∀ t, α (0, t) = x t := fun _ => rfl
    have hB : ∀ i t, α (bt i t) = bk i (cX x t) := fun i t => by
      show cZK x (i + i, t) = bk i (cX x t)
      show cond (par (i + i)) _ (bk (half (i + i)) (cX x t)) = _
      rw [par_dbl, half_dbl]; rfl
    have hC : ∀ i t, α (cv (i + 1) t) = (x t && cy (i + 1) (cX x t)) := fun i t => by
      show cZK x (i + i + 1, t) = _
      show cond (par (i + i + 1)) (x t && cy (half (i + i + 1) + 1) (cX x t)) _ = _
      rw [par_dbl1, half_dbl1]; rfl
    rw [cnf_app_eq, LibAccB2Sig3.unit_any α x h0 n]
    show (true && cnfT α (initK (j + 1) ++ (stepsK (j + 1) n ++ [[(true, bt j n)]]))) = true
    rw [cnf_app_eq, cnf_app_eq, init_any α x hB, steps_any α x (j + 1) h0 hB hC n]
    show (true && (true && (true && ((α (bt j n) || false) && true)))) = true
    rw [hB, hb]; rfl⟩⟩⟩

end LibAccCtrK

#print axioms LibAccCtrK.cy
#print axioms LibAccCtrK.half_succ
#print axioms LibAccCtrK.bk_succ
#print axioms LibAccCtrK.cy_and
#print axioms LibAccCtrK.bk_zero
#print axioms LibAccCtrK.bk_add
#print axioms LibAccCtrK.bt
#print axioms LibAccCtrK.cv
#print axioms LibAccCtrK.fa2
#print axioms LibAccCtrK.fd2
#print axioms LibAccCtrK.gi
#print axioms LibAccCtrK.lay
#print axioms LibAccCtrK.stepsK
#print axioms LibAccCtrK.initK
#print axioms LibAccCtrK.ctrK
#print axioms LibAccCtrK.lay_sound
#print axioms LibAccCtrK.steps_sound
#print axioms LibAccCtrK.init_sound
#print axioms LibAccCtrK.ctrK_sound
#print axioms LibAccCtrK.par_dbl
#print axioms LibAccCtrK.half_dbl
#print axioms LibAccCtrK.half_dbl1
#print axioms LibAccCtrK.par_dbl1
#print axioms LibAccCtrK.cZK
#print axioms LibAccCtrK.lay_any
#print axioms LibAccCtrK.steps_any
#print axioms LibAccCtrK.init_any
#print axioms LibAccCtrK.sig3_bk
