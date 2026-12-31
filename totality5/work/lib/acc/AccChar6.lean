/-
  lib/acc/AccChar6.lean — T46 shared library, P vs NP cell 5' (round 1023, Davenport ladder step 1).
  **Characters of Z_6^B over F_7** (for the van Emde Boas-Kruyswijk / Alford-Granville-Pomerance zero-sum bound,
  Annals 140 (1994) Thm 1.1, original checked). zeta = 3 has order 6 in F_7 (zp, zp6, zp_md); the root sum
  rs u = sum_{t<6} zeta^(t u) is 6 at u = 0 mod 6 and 0 otherwise (rs_val); the grid sum over c in {0..5}^B of the
  character chi c v is the product of root sums (csum_chi), which is 0 unless every coordinate of v is 0 mod 6
  (rsP_zero) and +-1 otherwise (rsP_one). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3NLogN
namespace LibAccChar6
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)

/-- F_7. -/
abbrev F7 := ZN 6
def K7 : CRing F7 := znR 6

/-- zeta = 3 has order 6 in F_7. -/
def zp : Nat → F7
  | 0 => K7.one
  | t + 1 => K7.mul (zp t) (LibMod.mk 6 3)

theorem zp6 : zp 6 = K7.one := LibMod.ext 6 rfl

theorem mul1 (x : F7) : K7.mul x K7.one = x := by show (znR 6).mul x (znR 6).one = x; lib_ring

theorem zp_add (a : Nat) : ∀ b, zp (a + b) = K7.mul (zp a) (zp b)
  | 0 => by show zp a = K7.mul (zp a) K7.one; exact (mul1 (zp a)).symm
  | b + 1 => by
    show K7.mul (zp (a + b)) (LibMod.mk 6 3) = K7.mul (zp a) (K7.mul (zp b) (LibMod.mk 6 3))
    rw [zp_add a b]; exact K7.mul_assoc _ _ _

theorem zp_per : ∀ k a, zp (a + 6 * k) = zp a
  | 0, a => rfl
  | k + 1, a => by
    have e : a + 6 * (k + 1) = (a + 6 * k) + 6 := by
      show a + (6 * k + 6) = a + 6 * k + 6; rw [Nat.add_assoc]
    rw [e, zp_add, zp6, mul1, zp_per k a]

theorem zp_md (a : Nat) : zp a = zp (md 6 a) := by
  have sp := LibMod.spec 6 a
  have e : a = md 6 a + 6 * LibMod.dv 6 a := by rw [Nat.add_comm]; exact sp
  conv => lhs; rw [e]
  exact zp_per _ _

/-- Sum of f t over t < 6. -/
def sum6 (f : Nat → F7) : F7 := K7.add (K7.add (K7.add (K7.add (K7.add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

theorem sum6_congr (f g : Nat → F7) (h : ∀ t, f t = g t) : sum6 f = sum6 g := by
  unfold sum6; rw [h 0, h 1, h 2, h 3, h 4, h 5]

theorem sum6_mulr (f : Nat → F7) (z : F7) : sum6 (fun t => K7.mul (f t) z) = K7.mul (sum6 f) z := by
  show (znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).mul (f 0) z) ((znR 6).mul (f 1) z))
    ((znR 6).mul (f 2) z)) ((znR 6).mul (f 3) z)) ((znR 6).mul (f 4) z)) ((znR 6).mul (f 5) z)
    = (znR 6).mul ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) z
  lib_ring

theorem sum6_mull (f : Nat → F7) (z : F7) : sum6 (fun t => K7.mul z (f t)) = K7.mul z (sum6 f) := by
  show (znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).mul z (f 0)) ((znR 6).mul z (f 1)))
    ((znR 6).mul z (f 2))) ((znR 6).mul z (f 3))) ((znR 6).mul z (f 4))) ((znR 6).mul z (f 5))
    = (znR 6).mul z ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add ((znR 6).add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5))
  lib_ring

/-- The six-term root sum: sum_{t<6} zeta^(t u). -/
def rs (u : Nat) : F7 := sum6 (fun t => zp (t * u))

theorem zp_mul_md (t u : Nat) : zp (t * u) = zp (t * md 6 u) := by
  rw [zp_md (t * u), zp_md (t * md 6 u), LibMod.md_mul_r (by decide : 0 < 6)]

theorem rs_md (u : Nat) : rs u = rs (md 6 u) := by
  unfold rs
  exact sum6_congr _ _ (fun t => by rw [zp_mul_md t u, zp_mul_md t (md 6 u), LibMod.md_md (by decide : 0 < 6)])

/-- **Orthogonality on Z_6:** the root sum is 6 at u = 0 mod 6 and 0 otherwise. -/
theorem rs_val (u : Nat) : rs u = cond (Nat.beq (md 6 u) 0) (LibMod.mk 6 6) K7.zero := by
  rw [rs_md]
  have h := LibMod.md_lt (by decide : 0 < 6) u
  generalize md 6 u = v at h
  match v, h with
  | 0, _ => exact LibMod.ext 6 rfl
  | 1, _ => exact LibMod.ext 6 rfl
  | 2, _ => exact LibMod.ext 6 rfl
  | 3, _ => exact LibMod.ext 6 rfl
  | 4, _ => exact LibMod.ext 6 rfl
  | 5, _ => exact LibMod.ext 6 rfl
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

/-- The character c of Z_6^B at v: prod_{b<B} zeta^(c_b v_b). -/
def chi (c v : Nat → Nat) : Nat → F7
  | 0 => K7.one
  | B + 1 => K7.mul (chi c v B) (zp (c B * v B))

theorem chi_congr (c c' v : Nat → Nat) : ∀ B, (∀ b, b < B → c b = c' b) → chi c v B = chi c' v B
  | 0, _ => rfl
  | B + 1, h => by
    show K7.mul (chi c v B) (zp (c B * v B)) = K7.mul (chi c' v B) (zp (c' B * v B))
    rw [chi_congr c c' v B (fun b hb => h b (Nat.lt_succ_of_lt hb)), h B (Nat.lt_succ_self B)]

def setN (c : Nat → Nat) (B t : Nat) : Nat → Nat := fun b => cond (Nat.beq b B) t (c b)

/-- Sum over the grid c in {0..5}^B (other coordinates 0). -/
def csum (F : (Nat → Nat) → F7) : Nat → F7
  | 0 => F (fun _ => 0)
  | B + 1 => sum6 (fun t => csum (fun c => F (setN c B t)) B)

theorem csum_congr (F G : (Nat → Nat) → F7) (h : ∀ c, F c = G c) : ∀ B, csum F B = csum G B
  | 0 => h _
  | B + 1 => by
    show sum6 (fun t => csum (fun c => F (setN c B t)) B) = sum6 (fun t => csum (fun c => G (setN c B t)) B)
    exact sum6_congr _ _ (fun t => csum_congr _ _ (fun c => h _) B)

theorem csum_mulr (F : (Nat → Nat) → F7) (z : F7) : ∀ B, csum (fun c => K7.mul (F c) z) B = K7.mul (csum F B) z
  | 0 => rfl
  | B + 1 => by
    show sum6 (fun t => csum (fun c => K7.mul (F (setN c B t)) z) B) = K7.mul (sum6 (fun t => csum (fun c => F (setN c B t)) B)) z
    rw [sum6_congr _ _ (fun t => csum_mulr (fun c => F (setN c B t)) z B)]
    exact sum6_mulr _ z

/-- Product of the root sums over the coordinates. -/
def rsP (v : Nat → Nat) : Nat → F7
  | 0 => K7.one
  | B + 1 => K7.mul (rsP v B) (rs (v B))

/-- **Grid sum of a character = product of root sums.** -/
theorem csum_chi (v : Nat → Nat) : ∀ B, csum (fun c => chi c v B) B = rsP v B
  | 0 => rfl
  | B + 1 => by
    show sum6 (fun t => csum (fun c => K7.mul (chi (setN c B t) v B) (zp (setN c B t B * v B))) B) = K7.mul (rsP v B) (rs (v B))
    have e : ∀ t, csum (fun c => K7.mul (chi (setN c B t) v B) (zp (setN c B t B * v B))) B = K7.mul (rsP v B) (zp (t * v B)) := fun t => by
      rw [csum_congr _ (fun c => K7.mul (chi c v B) (zp (t * v B))) (fun c => by
        rw [chi_congr (setN c B t) c v B (fun b hb => by
          show cond (Nat.beq b B) t (c b) = c b
          rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hb; exact Nat.lt_irrefl B hb)]; rfl)]
        show K7.mul (chi c v B) (zp (cond (Nat.beq B B) t (c B) * v B)) = _
        rw [LibMod.beq_self]; rfl) B, csum_mulr, csum_chi v B]
    rw [sum6_congr _ _ e, sum6_mull]; rfl

/-- All coordinates b < B of v are 0 mod 6. -/
def allZ6 (v : Nat → Nat) : Nat → Bool
  | 0 => true
  | B + 1 => allZ6 v B && Nat.beq (md 6 (v B)) 0

theorem rsP_zero (v : Nat → Nat) : ∀ B, allZ6 v B = false → rsP v B = K7.zero
  | 0, h => absurd h (fun q => Bool.noConfusion q)
  | B + 1, h => by
    show K7.mul (rsP v B) (rs (v B)) = K7.zero
    have h' : (allZ6 v B && Nat.beq (md 6 (v B)) 0) = false := h
    cases e : allZ6 v B
    · rw [rsP_zero v B e]; show (znR 6).mul (znR 6).zero _ = (znR 6).zero; lib_ring
    · rw [e] at h'
      have h2 : Nat.beq (md 6 (v B)) 0 = false := h'
      rw [rs_val, h2]; show (znR 6).mul _ (znR 6).zero = (znR 6).zero; lib_ring

/-- At a zero vector the product is (+-1), in particular nonzero. -/
theorem rsP_one (v : Nat → Nat) : ∀ B, allZ6 v B = true → (rsP v B).val = 1 ∨ (rsP v B).val = 6
  | 0, _ => .inl rfl
  | B + 1, h => by
    have h' : (allZ6 v B && Nat.beq (md 6 (v B)) 0) = true := h
    have a1 : allZ6 v B = true := by
      cases e : allZ6 v B
      · rw [e] at h'; exact absurd h' (fun q => Bool.noConfusion q)
      · rfl
    rw [a1] at h'
    have h2 : Nat.beq (md 6 (v B)) 0 = true := h'
    show (K7.mul (rsP v B) (rs (v B))).val = 1 ∨ (K7.mul (rsP v B) (rs (v B))).val = 6
    rw [rs_val, h2]
    match rsP_one v B a1 with
    | .inl h1 =>
      have : rsP v B = LibMod.mk 6 1 := LibMod.ext 6 h1
      rw [this]; exact .inr rfl
    | .inr h6 =>
      have : rsP v B = LibMod.mk 6 6 := LibMod.ext 6 h6
      rw [this]; exact .inl rfl

end LibAccChar6

#print axioms LibAccChar6.K7
#print axioms LibAccChar6.zp
#print axioms LibAccChar6.zp6
#print axioms LibAccChar6.mul1
#print axioms LibAccChar6.zp_add
#print axioms LibAccChar6.zp_per
#print axioms LibAccChar6.zp_md
#print axioms LibAccChar6.sum6
#print axioms LibAccChar6.sum6_congr
#print axioms LibAccChar6.sum6_mulr
#print axioms LibAccChar6.sum6_mull
#print axioms LibAccChar6.rs
#print axioms LibAccChar6.zp_mul_md
#print axioms LibAccChar6.rs_md
#print axioms LibAccChar6.rs_val
#print axioms LibAccChar6.chi
#print axioms LibAccChar6.chi_congr
#print axioms LibAccChar6.setN
#print axioms LibAccChar6.csum
#print axioms LibAccChar6.csum_congr
#print axioms LibAccChar6.csum_mulr
#print axioms LibAccChar6.rsP
#print axioms LibAccChar6.csum_chi
#print axioms LibAccChar6.allZ6
#print axioms LibAccChar6.rsP_zero
#print axioms LibAccChar6.rsP_one
