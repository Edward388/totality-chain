/-
  lib/acc/AccZ3Orth.lean — T46 shared library, P vs NP cell 5' (round 640, ladder Y10e). Character orthogonality on
  Z_3^r: summing w^(sum_g b_g t_g) over all b in {0,1,2}^r gives (3^r [t_g = 0 mod 3 for all g < r], 0) (orthP), so
  with cI k = 2 Re w^k, sum_b cI (sum_g b_g t_g) = 2 * 3^r * indP r t (orthI). Also sums over b commute with cube
  sums (bsumI_isum) and pull out constants (bsumI_mul). Used to turn |character sums|^2 into collision counts
  (ladder Y10, PNP_MAG 636).
    upd, bself, bne, upd_lt, upd_self, gs, gs_congr, bsumP, bsumI, bsumP_congr, bsumI_congr, pmul_padd_r,
    bsumP_mul, e3, indP, pw_jt, tri, orthP, lam_padd, lam_bsum, orthI, bsumI_add, bsumI_mul, bsumI_isum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEisRun
namespace LibAccZ3Orth
set_option autoImplicit false
open LibAccEisQ (padd)
open LibAccEisSum (pmul psc lam pw cI isum pw_add pmul_comm lam_pw)
open LibAccEisRun (pmul_padd pw_mul3)
open LibMod (md)

def upd (b : Nat → Nat) (r v : Nat) : Nat → Nat := fun g => cond (Nat.beq g r) v (b g)

theorem bself : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => bself n

theorem bne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => bne a b (fun e => h (congrArg (· + 1) e))

theorem upd_lt (b : Nat → Nat) (r v g : Nat) (h : g < r) : upd b r v g = b g := by
  show cond (Nat.beq g r) v (b g) = b g
  rw [bne g r (Nat.ne_of_lt h)]; rfl

theorem upd_self (b : Nat → Nat) (r v : Nat) : upd b r v r = v := by
  show cond (Nat.beq r r) v (b r) = v
  rw [bself]; rfl

/-- Sum over g < r. -/
def gs : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | r + 1, F => gs r F + F r

theorem gs_congr : ∀ r (F G : Nat → Nat), (∀ g, g < r → F g = G g) → gs r F = gs r G
  | 0, _, _, _ => rfl
  | r + 1, F, G, h => by
    show gs r F + F r = gs r G + G r
    rw [gs_congr r F G (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

def bsumP : Nat → ((Nat → Nat) → Int × Int) → Int × Int
  | 0, G => G (fun _ => 0)
  | r + 1, G => padd (padd (bsumP r (fun b => G (upd b r 0))) (bsumP r (fun b => G (upd b r 1))))
      (bsumP r (fun b => G (upd b r 2)))

def bsumI : Nat → ((Nat → Nat) → Int) → Int
  | 0, G => G (fun _ => 0)
  | r + 1, G => bsumI r (fun b => G (upd b r 0)) + bsumI r (fun b => G (upd b r 1)) + bsumI r (fun b => G (upd b r 2))

theorem bsumP_congr : ∀ r (G H : (Nat → Nat) → Int × Int), (∀ b, G b = H b) → bsumP r G = bsumP r H
  | 0, _, _, h => h _
  | r + 1, G, H, h => by
    show padd (padd (bsumP r (fun b => G (upd b r 0))) (bsumP r (fun b => G (upd b r 1)))) (bsumP r (fun b => G (upd b r 2)))
      = padd (padd (bsumP r (fun b => H (upd b r 0))) (bsumP r (fun b => H (upd b r 1)))) (bsumP r (fun b => H (upd b r 2)))
    rw [bsumP_congr r _ _ (fun b => h (upd b r 0)), bsumP_congr r _ _ (fun b => h (upd b r 1)),
      bsumP_congr r _ _ (fun b => h (upd b r 2))]

theorem bsumI_congr : ∀ r (G H : (Nat → Nat) → Int), (∀ b, G b = H b) → bsumI r G = bsumI r H
  | 0, _, _, h => h _
  | r + 1, G, H, h => by
    show bsumI r (fun b => G (upd b r 0)) + bsumI r (fun b => G (upd b r 1)) + bsumI r (fun b => G (upd b r 2))
      = bsumI r (fun b => H (upd b r 0)) + bsumI r (fun b => H (upd b r 1)) + bsumI r (fun b => H (upd b r 2))
    rw [bsumI_congr r _ _ (fun b => h (upd b r 0)), bsumI_congr r _ _ (fun b => h (upd b r 1)),
      bsumI_congr r _ _ (fun b => h (upd b r 2))]

theorem pmul_padd_r (p q z : Int × Int) : pmul (padd p q) z = padd (pmul p z) (pmul q z) := by
  rw [pmul_comm, pmul_padd, pmul_comm z p, pmul_comm z q]

theorem bsumP_mul (z : Int × Int) : ∀ r (G : (Nat → Nat) → Int × Int),
    bsumP r (fun b => pmul (G b) z) = pmul (bsumP r G) z
  | 0, _ => rfl
  | r + 1, G => by
    show padd (padd (bsumP r (fun b => pmul (G (upd b r 0)) z)) (bsumP r (fun b => pmul (G (upd b r 1)) z)))
        (bsumP r (fun b => pmul (G (upd b r 2)) z))
      = pmul (padd (padd (bsumP r (fun b => G (upd b r 0))) (bsumP r (fun b => G (upd b r 1)))) (bsumP r (fun b => G (upd b r 2)))) z
    rw [bsumP_mul z r, bsumP_mul z r, bsumP_mul z r, pmul_padd_r, pmul_padd_r]

def e3 (k : Nat) : Int :=
  match md 3 k with
  | 0 => 1
  | _ + 1 => 0

def indP : Nat → (Nat → Nat) → Int
  | 0, _ => 1
  | r + 1, t => indP r t * e3 (t r)

theorem pw_jt (j t : Nat) : pw (j * t) = pw (j * md 3 t) := by
  have hs := LibMod.spec 3 t
  have e : j * t = 3 * (j * LibMod.dv 3 t) + j * md 3 t := by
    have h2 := congrArg (j * ·) hs
    show j * t = 3 * (j * LibMod.dv 3 t) + j * md 3 t
    rw [show 3 * (j * LibMod.dv 3 t) = j * (3 * LibMod.dv 3 t) by lib_nat, ← Nat.left_distrib]
    exact h2
  rw [e, pw_mul3]

/-- 1 + w^t + w^(2t) = 3 [3 | t]. -/
theorem tri (t : Nat) : padd (padd (pw (0 * t)) (pw (1 * t))) (pw (2 * t)) = (3 * e3 t, 0) := by
  rw [pw_jt 0 t, pw_jt 1 t, pw_jt 2 t]
  unfold e3
  have hc : md 3 t < 3 := LibMod.md_lt (Nat.succ_pos 2) t
  generalize md 3 t = s at hc ⊢
  match s, hc with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- **Orthogonality on Z_3^r.** -/
theorem orthP (t : Nat → Nat) : ∀ r, bsumP r (fun b => pw (gs r (fun g => b g * t g))) = ((3 : Int) ^ r * indP r t, 0)
  | 0 => rfl
  | r + 1 => by
    have hb : ∀ (v : Nat) (b : Nat → Nat), pw (gs (r + 1) (fun g => upd b r v g * t g))
        = pmul (pw (gs r (fun g => b g * t g))) (pw (v * t r)) := by
      intro v b
      show pw (gs r (fun g => upd b r v g * t g) + upd b r v r * t r) = _
      rw [gs_congr r _ (fun g => b g * t g) (fun g hg => by rw [upd_lt b r v g hg]), upd_self, pw_add]
    show padd (padd (bsumP r (fun b => pw (gs (r + 1) (fun g => upd b r 0 g * t g))))
        (bsumP r (fun b => pw (gs (r + 1) (fun g => upd b r 1 g * t g)))))
        (bsumP r (fun b => pw (gs (r + 1) (fun g => upd b r 2 g * t g)))) = _
    rw [bsumP_congr r _ _ (hb 0), bsumP_congr r _ _ (hb 1), bsumP_congr r _ _ (hb 2),
      bsumP_mul, bsumP_mul, bsumP_mul, ← pmul_padd, ← pmul_padd, tri, orthP t r]
    show pmul ((3 : Int) ^ r * indP r t, 0) (3 * e3 (t r), 0) = ((3 : Int) ^ (r + 1) * (indP r t * e3 (t r)), 0)
    have hp : (3 : Int) ^ (r + 1) = (3 : Int) ^ r * 3 := rfl
    rw [hp]
    generalize indP r t = I
    generalize e3 (t r) = E
    generalize (3 : Int) ^ r = P
    unfold pmul; dsimp only
    rw [show P * I * (3 * E) - 0 * 0 = P * 3 * (I * E) by lib_int, show P * I * 0 + 0 * (3 * E) - 0 * 0 = (0 : Int) by lib_int]

theorem lam_padd (p q : Int × Int) : lam (padd p q) = lam p + lam q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold lam padd; dsimp only; lib_int

theorem lam_bsum : ∀ r (G : (Nat → Nat) → Int × Int), lam (bsumP r G) = bsumI r (fun b => lam (G b))
  | 0, _ => rfl
  | r + 1, G => by
    show lam (padd (padd (bsumP r (fun b => G (upd b r 0))) (bsumP r (fun b => G (upd b r 1)))) (bsumP r (fun b => G (upd b r 2))))
      = bsumI r (fun b => lam (G (upd b r 0))) + bsumI r (fun b => lam (G (upd b r 1))) + bsumI r (fun b => lam (G (upd b r 2)))
    rw [lam_padd, lam_padd, lam_bsum r, lam_bsum r, lam_bsum r]

/-- **sum_b cI (sum_g b_g t_g) = 2 * 3^r * [all t_g = 0 mod 3].** -/
theorem orthI (t : Nat → Nat) (r : Nat) :
    bsumI r (fun b => cI (gs r (fun g => b g * t g))) = 2 * ((3 : Int) ^ r * indP r t) := by
  rw [← bsumI_congr r _ _ (fun b => lam_pw (gs r (fun g => b g * t g))), ← lam_bsum, orthP]
  show 2 * ((3 : Int) ^ r * indP r t) - 0 = 2 * ((3 : Int) ^ r * indP r t)
  generalize (3 : Int) ^ r * indP r t = X; lib_int

theorem bsumI_add : ∀ r (G H : (Nat → Nat) → Int), bsumI r (fun b => G b + H b) = bsumI r G + bsumI r H
  | 0, _, _ => rfl
  | r + 1, G, H => by
    show bsumI r (fun b => G (upd b r 0) + H (upd b r 0)) + bsumI r (fun b => G (upd b r 1) + H (upd b r 1))
        + bsumI r (fun b => G (upd b r 2) + H (upd b r 2))
      = bsumI r (fun b => G (upd b r 0)) + bsumI r (fun b => G (upd b r 1)) + bsumI r (fun b => G (upd b r 2))
        + (bsumI r (fun b => H (upd b r 0)) + bsumI r (fun b => H (upd b r 1)) + bsumI r (fun b => H (upd b r 2)))
    rw [bsumI_add r, bsumI_add r, bsumI_add r]
    generalize bsumI r (fun b => G (upd b r 0)) = a1
    generalize bsumI r (fun b => G (upd b r 1)) = a2
    generalize bsumI r (fun b => G (upd b r 2)) = a3
    generalize bsumI r (fun b => H (upd b r 0)) = c1
    generalize bsumI r (fun b => H (upd b r 1)) = c2
    generalize bsumI r (fun b => H (upd b r 2)) = c3
    lib_int

theorem bsumI_mul (c : Int) : ∀ r (G : (Nat → Nat) → Int), bsumI r (fun b => c * G b) = c * bsumI r G
  | 0, _ => rfl
  | r + 1, G => by
    show bsumI r (fun b => c * G (upd b r 0)) + bsumI r (fun b => c * G (upd b r 1)) + bsumI r (fun b => c * G (upd b r 2))
      = c * (bsumI r (fun b => G (upd b r 0)) + bsumI r (fun b => G (upd b r 1)) + bsumI r (fun b => G (upd b r 2)))
    rw [bsumI_mul c r, bsumI_mul c r, bsumI_mul c r]
    generalize bsumI r (fun b => G (upd b r 0)) = a1
    generalize bsumI r (fun b => G (upd b r 1)) = a2
    generalize bsumI r (fun b => G (upd b r 2)) = a3
    lib_int

/-- **b-sums commute with cube sums.** -/
theorem bsumI_isum (r : Nat) : ∀ n (F : (Nat → Nat) → List Bool → Int),
    bsumI r (fun b => isum n (F b)) = isum n (fun x => bsumI r (fun b => F b x))
  | 0, _ => rfl
  | n + 1, F => by
    show bsumI r (fun b => isum n (fun w => F b (false :: w)) + isum n (fun w => F b (true :: w)))
      = isum n (fun w => bsumI r (fun b => F b (false :: w))) + isum n (fun w => bsumI r (fun b => F b (true :: w)))
    rw [bsumI_add, bsumI_isum r n, bsumI_isum r n]

end LibAccZ3Orth

#print axioms LibAccZ3Orth.upd
#print axioms LibAccZ3Orth.bself
#print axioms LibAccZ3Orth.bne
#print axioms LibAccZ3Orth.upd_lt
#print axioms LibAccZ3Orth.upd_self
#print axioms LibAccZ3Orth.gs
#print axioms LibAccZ3Orth.gs_congr
#print axioms LibAccZ3Orth.bsumP
#print axioms LibAccZ3Orth.bsumI
#print axioms LibAccZ3Orth.bsumP_congr
#print axioms LibAccZ3Orth.bsumI_congr
#print axioms LibAccZ3Orth.pmul_padd_r
#print axioms LibAccZ3Orth.bsumP_mul
#print axioms LibAccZ3Orth.e3
#print axioms LibAccZ3Orth.indP
#print axioms LibAccZ3Orth.pw_jt
#print axioms LibAccZ3Orth.tri
#print axioms LibAccZ3Orth.orthP
#print axioms LibAccZ3Orth.lam_padd
#print axioms LibAccZ3Orth.lam_bsum
#print axioms LibAccZ3Orth.orthI
#print axioms LibAccZ3Orth.bsumI_add
#print axioms LibAccZ3Orth.bsumI_mul
#print axioms LibAccZ3Orth.bsumI_isum
