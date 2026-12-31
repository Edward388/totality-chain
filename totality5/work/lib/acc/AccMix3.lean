/-
  lib/acc/AccMix3.lean — T46 shared library, P vs NP cell 5' (round 983, W66mix). **A MOD_6 top whose count is
  constant mod 3 on a subcube is an XOR top there.** gc counts the gates that are on; its parity is the XOR of the
  gates (par_gc), and the count mod 6 is fixed by its parity and its residue mod 3 (md6_split via AccCrt6.crt6, with
  the representative v6 b c = 3 [b] + 4 c). top_xor: if phi(count mod 6) computes T on the subcube ext n' and the
  count is constant mod 3 there, then T = XOR of the gates xor a constant, provided phi separates the two parities.
  mix3S: then every cut hh with nonzero Lf across it costs hh (n' - hh) <= 48 W (one constant gate with no wires is
  added and AccW66Sub.main_genS applies). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Sub
import lib.acc.AccCrt6
import lib.acc.AccBkGate
namespace LibAccMix3
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb)
open LibAccW65Sum (gs_le)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccGateMerge (xsF_congr)
open LibAccW65Stmt (wiresM)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW66Sub (ext main_genS)

/-- Number of gates that are on. -/
def gc (F : Nat → (Nat → Bool) → Bool) (r : Nat) (y : Nat → Bool) : Nat := gsum (fun i => ind (F i y)) r

theorem md2_ind (s : Nat) (x b : Bool) (h : md 2 s = cond x 1 0) : md 2 (s + ind b) = cond (xor x b) 1 0 := by
  rw [← LibMod.md_add_l (by decide), h]
  cases x <;> cases b <;> rfl

theorem par_gc (F : Nat → (Nat → Bool) → Bool) (y : Nat → Bool) : ∀ r, md 2 (gc F r y) = cond (xsF F r y) 1 0
  | 0 => rfl
  | r + 1 => md2_ind (gc F r y) (xsF F r y) (F r y) (par_gc F y r)

/-- The value with parity b and residue c mod 3. -/
def v6 (b : Bool) (c : Nat) : Nat := 3 * cond b 1 0 + 4 * c

theorem v6_2 (b : Bool) (c : Nat) : md 2 (v6 b c) = cond b 1 0 := by
  have e : v6 b c = cond b 1 0 + 2 * (cond b 1 0 + 2 * c) := by unfold v6; generalize cond b 1 0 = t; lib_nat
  rw [e, ← LibMod.md_add_l (by decide), LibMod.md_add_mul (by decide)]
  cases b <;> rfl

theorem v6_3 (b : Bool) (c : Nat) : md 3 (v6 b c) = md 3 c := by
  have e : v6 b c = c + 3 * (cond b 1 0 + c) := by unfold v6; generalize cond b 1 0 = t; lib_nat
  rw [e, LibMod.md_add_mul (by decide)]

/-- The count mod 6 is fixed by its parity and its residue mod 3. -/
theorem md6_split (s c : Nat) (b : Bool) (h2 : md 2 s = cond b 1 0) (h3 : md 3 s = md 3 c) : md 6 s = md 6 (v6 b c) := by
  have e := LibAccCrt6.crt6 s (v6 b c)
  rw [h2, h3, v6_2, v6_3, LibMod.beq_self, LibMod.beq_self] at e
  exact Nat.eq_of_beq_eq_true e

/-- **A MOD_6 top whose residue mod 3 is constant on the subcube acts there as an XOR top plus a constant.** -/
theorem top_xor (F : Nat → (Nat → Bool) → Bool) (r n' c : Nat) (φ : Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y, φ (md 6 (gc F r (ext n' y))) = T y) (h3 : ∀ y, md 3 (gc F r (ext n' y)) = md 3 c)
    (hψ : φ (md 6 (v6 false c)) ≠ φ (md 6 (v6 true c))) :
    ∀ y, xor (xsF F r (ext n' y)) (φ (md 6 (v6 false c))) = T y := by
  intro y
  rw [← hC y, md6_split (gc F r (ext n' y)) c (xsF F r (ext n' y)) (par_gc F _ r) (h3 y)]
  cases hx : xsF F r (ext n' y)
  · exact Bool.false_xor _
  · rw [Bool.true_xor]
    cases e1 : φ (md 6 (v6 false c)) <;> cases e2 : φ (md 6 (v6 true c))
    · rw [e1, e2] at hψ; exact absurd rfl hψ
    · rfl
    · rfl
    · rw [e1, e2] at hψ; exact absurd rfl hψ

theorem gs_zero (n : Nat) : gsum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show gsum (fun _ => 0) n + 0 = 0; rw [ih]

/-- **The mod-3-constant subcube costs quadratically many wires.** A depth-2 circuit with bottom gates
    h_g((sum a_g y) mod 6), a_g < 6, and top phi(count of gates on, mod 6), computing T on the subcube where inputs
    from n' on are 1, with the count constant mod 3 there and phi separating the two parities: every cut hh with
    nonzero Lf across it costs hh (n' - hh) <= 48 W. -/
theorem mix3S (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n n' hh c : Nat)
    (φ : Nat → Bool) (ha : ∀ g i, a g i < 6) (hn : n' ≤ n) (hhn : hh ≤ n')
    (hC : ∀ y, φ (md 6 (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y))) = T y)
    (h3 : ∀ y, md 3 (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y)) = md 3 c)
    (hψ : φ (md 6 (v6 false c)) ≠ φ (md 6 (v6 true c)))
    (hT : ∀ x y β, x < hh → hh ≤ y → y < n' → Lf (Jb x y β) n' T ≠ .z) :
    hh * (n' - hh) ≤ 48 * wiresM a r n := by
  let t0 := φ (md 6 (v6 false c))
  let a' : Nat → Nat → Nat := fun g i => cond (Nat.blt g r) (a g i) 0
  let h' : Nat → Nat → Bool := fun g v => cond (Nat.blt g r) (h g v) t0
  have ha' : ∀ g i, a' g i < 6 := fun g i => by
    show cond (Nat.blt g r) (a g i) 0 < 6
    cases Nat.blt g r
    · exact Nat.succ_pos 5
    · exact ha g i
  have xr : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r y = xsF (fun g y => h g (md 6 (sw (a g) y n))) r y :=
    fun y => xsF_congr _ _ y r (fun g hg => by
      have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
      show cond (Nat.blt g r) (h g (md 6 (sw (fun i => cond (Nat.blt g r) (a g i) 0) y n))) t0 = _
      rw [hb]; rfl)
  have last : ∀ y, h' r (md 6 (sw (a' r) y n)) = t0 := fun y => by
    show cond (Nat.blt r r) _ t0 = t0
    rw [blt_self r]; rfl
  have hC' : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) (r + 1) (ext n' y) = T y := fun y => by
    show xor (xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r (ext n' y)) (h' r (md 6 (sw (a' r) (ext n' y) n))) = T y
    rw [xr, last]
    exact top_xor _ r n' c φ T hC h3 hψ y
  have m := main_genS T h' a' (r + 1) n n' hh ha' hn hhn hC' hT
  have hw : wiresM a' (r + 1) n = wiresM a r n := by
    show gsum (fun g => gsum (fun e => ind (!Nat.beq (a' g e) 0)) n) r + gsum (fun e => ind (!Nat.beq (a' r e) 0)) n
      = gsum (fun g => gsum (fun e => ind (!Nat.beq (a g e) 0)) n) r
    have z : gsum (fun e => ind (!Nat.beq (a' r e) 0)) n = 0 := by
      rw [gsum_congr _ (fun _ => 0) n (fun e _ => by
        show ind (!Nat.beq (cond (Nat.blt r r) (a r e) 0) 0) = 0
        rw [blt_self r]; rfl)]
      exact gs_zero n
    rw [z, Nat.add_zero]
    exact gsum_congr _ _ r (fun g hg => by
      have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
      exact gsum_congr _ _ n (fun e _ => by
        show ind (!Nat.beq (cond (Nat.blt g r) (a g e) 0) 0) = _
        rw [hb]; rfl))
  rw [hw] at m; exact m
where
  blt_self (r : Nat) : Nat.blt r r = false := by
    cases h : Nat.blt r r
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_succ_le_self r)

end LibAccMix3

#print axioms LibAccMix3.gc
#print axioms LibAccMix3.md2_ind
#print axioms LibAccMix3.par_gc
#print axioms LibAccMix3.v6
#print axioms LibAccMix3.v6_2
#print axioms LibAccMix3.v6_3
#print axioms LibAccMix3.md6_split
#print axioms LibAccMix3.top_xor
#print axioms LibAccMix3.gs_zero
#print axioms LibAccMix3.mix3S
