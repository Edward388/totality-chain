/-
  lib/acc/AccMagKhrMod.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (d) of work/PNP_MAG.md): the
  De Morgan formula measures (Khrapchenko, Andreev/shrinkage) give no lower bound for ACC0 formulas.
    parA, ev_parA, sz_parA, dp_parA   parity of x_0..x_{k-1} is one MOD2 gate over the variables: size 1, depth 1
    KhrSound, khr_fails                a measure bounded by ACC0 size + 1 is at most 2 on parity, for every k
                                       (Khrapchenko's measure of parity is k²: it is not ACC0-sound for k ≥ 2)
    xor_agree, par_flip               fixing every variable but x_s leaves parity non-constant: the size-1 formula
                                       does not shrink under restrictions (no shrinkage exponent for MOD gates)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagWeakOrc

namespace LibAccMagKhrMod
open Found.Pnp815

def varsL : Nat → Nat → AFL
  | 0, _ => .nil
  | k + 1, i => .cons (.var i) (varsL k (i + 1))

/-- parity of x_i, ..., x_{i+k-1}. -/
def xorFrom (x : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, i => xor (x i) (xorFrom x k (i + 1))

def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- one MOD2 gate over x_0..x_{k-1}. -/
def parA (k : Nat) : AF := .modG 2 (varsL k 0)

theorem cnt_vars (x : Nat → Bool) : ∀ k i, cntM x 2 (varsL k i) = b2n (xorFrom x k i)
  | 0, _ => rfl
  | k + 1, i => by
    show (match x i with | true => wrapM 2 (cntM x 2 (varsL k (i + 1)) + 1) | false => cntM x 2 (varsL k (i + 1))) =
      b2n (xor (x i) (xorFrom x k (i + 1)))
    rw [cnt_vars x k (i + 1)]
    cases x i with
    | true => cases xorFrom x k (i + 1) with
      | true => rfl
      | false => rfl
    | false => cases xorFrom x k (i + 1) with
      | true => rfl
      | false => rfl

theorem ev_parA (x : Nat → Bool) (k : Nat) : evA x (parA k) = xorFrom x k 0 := by
  show (match cntM x 2 (varsL k 0) with | 0 => false | _ + 1 => true) = xorFrom x k 0
  rw [cnt_vars]
  cases xorFrom x k 0 with
  | true => rfl
  | false => rfl

theorem szL_vars : ∀ k i, szL (varsL k i) = 0
  | 0, _ => rfl
  | k + 1, i => by show 0 + szL (varsL k (i + 1)) = 0; rw [szL_vars k (i + 1)]

theorem sz_parA (k : Nat) : szA (parA k) = 1 := by
  show szL (varsL k 0) + 1 = 1; rw [szL_vars]

theorem dpL_vars : ∀ k i, dpL (varsL k i) = 0
  | 0, _ => rfl
  | k + 1, i => by show Nat.max 0 (dpL (varsL k (i + 1))) = 0; rw [dpL_vars k (i + 1)]; rfl

theorem dp_parA (k : Nat) : dpA (parA k) = 1 := by
  show dpL (varsL k 0) + 1 = 1; rw [dpL_vars]

/-- a measure is ACC0-sound if it is at most size + 1 of every ACC0 formula computing the function. -/
def KhrSound (μ : ((Nat → Bool) → Bool) → Nat) : Prop :=
  ∀ (f : AF) (g : (Nat → Bool) → Bool), (∀ x, evA x f = g x) → μ g ≤ szA f + 1

/-- **An ACC0-sound measure is at most 2 on parity of any number of variables.** -/
theorem khr_fails (μ : ((Nat → Bool) → Bool) → Nat) (h : KhrSound μ) (k : Nat) :
    μ (fun x => xorFrom x k 0) ≤ 2 := by
  have := h (parA k) (fun x => xorFrom x k 0) (fun x => ev_parA x k)
  rw [sz_parA] at this; exact this

theorem xor_agree (x y : Nat → Bool) : ∀ k s, (∀ j, s ≤ j → y j = x j) → xorFrom y k s = xorFrom x k s
  | 0, _, _ => rfl
  | k + 1, s, h => by
    show xor (y s) (xorFrom y k (s + 1)) = xor (x s) (xorFrom x k (s + 1))
    rw [h s (Nat.le_refl s), xor_agree x y k (s + 1) (fun j hj => h j (Nat.le_trans (Nat.le_succ s) hj))]

/-- **Flipping x_s flips the parity**: no restriction leaving x_s free makes it constant. -/
theorem par_flip (x y : Nat → Bool) (k s : Nat) (hs : y s = !x s) (h : ∀ j, s + 1 ≤ j → y j = x j) :
    xorFrom y (k + 1) s = !xorFrom x (k + 1) s := by
  show xor (y s) (xorFrom y k (s + 1)) = !xor (x s) (xorFrom x k (s + 1))
  rw [hs, xor_agree x y k (s + 1) h]
  cases x s with
  | true => cases xorFrom x k (s + 1) with
    | true => rfl
    | false => rfl
  | false => cases xorFrom x k (s + 1) with
    | true => rfl
    | false => rfl

end LibAccMagKhrMod

#print axioms LibAccMagKhrMod.cnt_vars
#print axioms LibAccMagKhrMod.ev_parA
#print axioms LibAccMagKhrMod.szL_vars
#print axioms LibAccMagKhrMod.sz_parA
#print axioms LibAccMagKhrMod.dpL_vars
#print axioms LibAccMagKhrMod.dp_parA
#print axioms LibAccMagKhrMod.khr_fails
#print axioms LibAccMagKhrMod.xor_agree
#print axioms LibAccMagKhrMod.par_flip
