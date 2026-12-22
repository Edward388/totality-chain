/-
  lib/acc/AccModqTarget.lean — T46 shared library, P vs NP cell 5' (round 270, wall W37 attack (a)): the target ω^{|x|}
  through MOD_q residue indicators. With cntB x the number of true bits, W(x) = ω^{cntB x} exactly (wL_pw); if
  ω^q ≡ 1 (mod p) then ω^n ≡ ω^{n mod q} (pw_mod), and ω^{n mod q} is the exact selection sum
  Σ_{r<q} ω^r·[n mod q = r] (selR_eq). Hence W(x) ≡ Σ_{r<q} ω^r·[cntB x ≡ r (mod q)] (wL_sel): the ω-power target is a
  fixed linear combination of the q residue indicators of the Hamming weight.
    cntB, pw, pw_add, pw_mul, wL_pw, pw_mod, beqT, beqF, selR, selR_zero, selR_eq, wL_sel
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSplitW

namespace LibAccModqTarget
open LibMod LibAccF3Deg LibAccFpDeg LibAccSplitW

def cntB : List Bool → Nat
  | [] => 0
  | b :: x => cond b (cntB x + 1) (cntB x)

def pw (w : Int) : Nat → Int
  | 0 => 1
  | n + 1 => pw w n * w

theorem pw_add (w : Int) (a : Nat) : ∀ b, pw w (a + b) = pw w a * pw w b
  | 0 => by show pw w a = pw w a * 1; generalize pw w a = A; lib_int
  | b + 1 => by
    show pw w (a + b) * w = pw w a * (pw w b * w)
    rw [pw_add w a b]; generalize pw w a = A; generalize pw w b = B; lib_int

theorem pw_mul (w : Int) (q : Nat) : ∀ a, pw w (q * a) = pw (pw w q) a
  | 0 => rfl
  | a + 1 => by
    show pw w (q * a + q) = pw (pw w q) a * pw w q
    rw [pw_add, pw_mul w q a]

theorem wL_pw (ω : Int) : ∀ x, wL ω x = pw ω (cntB x)
  | [] => rfl
  | false :: x => by show 1 * wL ω x = pw ω (cntB x); rw [wL_pw ω x]; generalize pw ω (cntB x) = A; lib_int
  | true :: x => by show ω * wL ω x = pw ω (cntB x) * ω; rw [wL_pw ω x]; generalize pw ω (cntB x) = A; lib_int

theorem pw_cong {p : Int} {a b : Int} (h : CongM p a b) : ∀ n, CongM p (pw a n) (pw b n)
  | 0 => cm_refl p 1
  | n + 1 => cm_mul (pw_cong h n) h

theorem pw_one : ∀ n, pw 1 n = 1
  | 0 => rfl
  | n + 1 => by show pw 1 n * 1 = 1; rw [pw_one n]; rfl

/-- **ω^q ≡ 1 ⇒ ω^n ≡ ω^(n mod q).** -/
theorem pw_mod {p ω : Int} {q : Nat} (h : CongM p (pw ω q) 1) (n : Nat) :
    CongM p (pw ω n) (pw ω (md q n)) := by
  have sn := spec q n
  have e : pw ω n = pw (pw ω q) (dv q n) * pw ω (md q n) := by
    rw [← pw_mul, ← pw_add, ← sn]
  rw [e]
  have h2 := cm_mul (pw_cong h (dv q n)) (cm_refl p (pw ω (md q n)))
  rw [pw_one] at h2
  exact cm_trans h2 (cm_of_eq (by generalize pw ω (md q n) = A; lib_int))

theorem beqT : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqT n

theorem beqF : ∀ n r : Nat, n ≠ r → Nat.beq n r = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | n + 1, r + 1, h => beqF n r (fun e => h (congrArg (· + 1) e))

/-- Σ_{r<R} ω^r · [n = r]. -/
def selR (ω : Int) (n : Nat) : Nat → Int
  | 0 => 0
  | R + 1 => selR ω n R + pw ω R * i3 (Nat.beq n R)

theorem selR_zero (ω : Int) (n : Nat) : ∀ R, R ≤ n → selR ω n R = 0
  | 0, _ => rfl
  | R + 1, h => by
    show selR ω n R + pw ω R * i3 (Nat.beq n R) = 0
    rw [selR_zero ω n R (Nat.le_of_succ_le h), beqF n R (fun e => Nat.lt_irrefl R (e ▸ h))]
    show 0 + pw ω R * 0 = 0
    generalize pw ω R = A; lib_int

/-- **the selection sum picks ω^n.** -/
theorem selR_eq (ω : Int) (n : Nat) : ∀ R, n < R → selR ω n R = pw ω n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | R + 1, h => by
    show selR ω n R + pw ω R * i3 (Nat.beq n R) = pw ω n
    match Nat.decEq n R with
    | isTrue e =>
      rw [selR_zero ω n R (Nat.le_of_eq e.symm), e, beqT R]
      show 0 + pw ω R * 1 = pw ω R
      generalize pw ω R = A; lib_int
    | isFalse ne =>
      rw [selR_eq ω n R (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne), beqF n R ne]
      show pw ω n + pw ω R * 0 = pw ω n
      generalize pw ω n = A; generalize pw ω R = B; lib_int

/-- **W(x) ≡ Σ_{r<q} ω^r·[|x| ≡ r (mod q)].** -/
theorem wL_sel {p ω : Int} {q : Nat} (hq : 0 < q) (h : CongM p (pw ω q) 1) (x : List Bool) :
    CongM p (wL ω x) (selR ω (md q (cntB x)) q) := by
  rw [wL_pw, selR_eq ω _ q (md_lt hq _)]
  exact pw_mod h (cntB x)

end LibAccModqTarget

#print axioms LibAccModqTarget.pw_add
#print axioms LibAccModqTarget.pw_mul
#print axioms LibAccModqTarget.wL_pw
#print axioms LibAccModqTarget.pw_cong
#print axioms LibAccModqTarget.pw_one
#print axioms LibAccModqTarget.pw_mod
#print axioms LibAccModqTarget.beqT
#print axioms LibAccModqTarget.beqF
#print axioms LibAccModqTarget.selR_zero
#print axioms LibAccModqTarget.selR_eq
#print axioms LibAccModqTarget.wL_sel
