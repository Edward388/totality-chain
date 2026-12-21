/-
  lib/acc/AccMagInAccD.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md; REQUESTS 2026-12-20 13:10/13:14,
  window 5's InAccD proposal): closure of a class measured by encoding length. Generic over a formula type F with an
  evaluation ev and an encoding length len (window 5's encA length); the two length facts it needs (negation adds a
  constant, fixing advice multiplies by a constant) are hypotheses, to be discharged on window 5's Pnp821 definitions.
    InD                class: ∃ e, ∀ n, some formula of length ≤ e·(n+1)^e decides L on length n
    pw_le_add, bnd_mono   (n+1)^e ≤ (n+1)^(e+k), e·(n+1)^e ≤ (e+k)·(n+1)^(e+k)
    ind_congr          pointwise-equal languages
    ind_neg            complement, if len (neg f) ≤ len f + c and neg flips the value
    add_bnd, mul_bnd   a ≤ e(n+1)^e ⇒ a + c and (k+1)a + (k+1) under the bound with a larger exponent
    ind_restr          any length map with len (r f) ≤ (k+1)·len f + (k+1) that keeps the value on each length
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccMagInAccD

def Lang := List Bool → Bool

def InD {F : Type} (ev : F → List Bool → Bool) (len : F → Nat) (L : Lang) : Prop :=
  ∃ e, ∀ n, ∃ f : F, len f ≤ e * (n + 1) ^ e ∧ ∀ x : List Bool, x.length = n → ev f x = L x

theorem one_le_pw (n : Nat) : ∀ e, 1 ≤ (n + 1) ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show 1 ≤ (n + 1) ^ e * (n + 1)
    have h := one_le_pw n e
    have h2 : (n + 1) ^ e * 1 ≤ (n + 1) ^ e * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))
    rw [Nat.mul_one] at h2
    exact Nat.le_trans h h2

theorem pw_le_add (n e : Nat) : ∀ k, (n + 1) ^ e ≤ (n + 1) ^ (e + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    show (n + 1) ^ e ≤ (n + 1) ^ (e + k) * (n + 1)
    have h2 : (n + 1) ^ (e + k) * 1 ≤ (n + 1) ^ (e + k) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))
    rw [Nat.mul_one] at h2
    exact Nat.le_trans (pw_le_add n e k) h2

theorem bnd_mono (n e k : Nat) : e * (n + 1) ^ e ≤ (e + k) * (n + 1) ^ (e + k) :=
  Nat.mul_le_mul (Nat.le_add_right e k) (pw_le_add n e k)

theorem ind_congr {F : Type} (ev : F → List Bool → Bool) (len : F → Nat) (L L' : Lang) (h : ∀ x, L x = L' x)
    (hL : InD ev len L) : InD ev len L' :=
  match hL with
  | ⟨e, he⟩ => ⟨e, fun n => match he n with
    | ⟨f, hf, hv⟩ => ⟨f, hf, fun x hx => (hv x hx).trans (h x)⟩⟩

/-- the additive step: a + c ≤ (e + c)·(n+1)^(e + c) when a ≤ e·(n+1)^e. -/
theorem add_bnd (n e c a : Nat) (ha : a ≤ e * (n + 1) ^ e) : a + c ≤ (e + c) * (n + 1) ^ (e + c) := by
  have h1 : a + c ≤ e * (n + 1) ^ (e + c) + c * (n + 1) ^ (e + c) :=
    Nat.add_le_add (Nat.le_trans ha (Nat.mul_le_mul_left e (pw_le_add n e c)))
      (by have h := Nat.mul_le_mul_left c (one_le_pw n (e + c)); rw [Nat.mul_one] at h; exact h)
  have h2 : e * (n + 1) ^ (e + c) + c * (n + 1) ^ (e + c) = (e + c) * (n + 1) ^ (e + c) := by
    generalize (n + 1) ^ (e + c) = P; lib_nat
  exact h2 ▸ h1

/-- **Complement.** -/
theorem ind_neg {F : Type} (ev : F → List Bool → Bool) (len : F → Nat) (neg : F → F) (c : Nat)
    (hlen : ∀ f, len (neg f) ≤ len f + c) (hev : ∀ f x, ev (neg f) x = !(ev f x)) (L : Lang)
    (hL : InD ev len L) : InD ev len (fun x => !(L x)) :=
  match hL with
  | ⟨e, he⟩ => ⟨e + c, fun n => match he n with
    | ⟨f, hf, hv⟩ => ⟨neg f, Nat.le_trans (hlen f) (add_bnd n e c _ hf),
        fun x hx => by rw [hev, hv x hx]⟩⟩

/-- the multiplicative step (c = k + 1). -/
theorem mul_bnd (n e k a : Nat) (ha : a ≤ e * (n + 1) ^ e) :
    (k + 1) * a + (k + 1) ≤ ((k + 1) * e + (k + 1)) * (n + 1) ^ ((k + 1) * e + (k + 1)) := by
  have q : (k + 1) * e = e + k * e := by lib_nat
  have h1 : (k + 1) * a ≤ (k + 1) * e * (n + 1) ^ e := by
    have h := Nat.mul_le_mul_left (k + 1) ha
    have q2 : (k + 1) * (e * (n + 1) ^ e) = (k + 1) * e * (n + 1) ^ e := by generalize (n + 1) ^ e = P; lib_nat
    exact q2 ▸ h
  have h3 : (n + 1) ^ e ≤ (n + 1) ^ ((k + 1) * e) := q ▸ pw_le_add n e (k * e)
  exact add_bnd n ((k + 1) * e) (k + 1) _ (Nat.le_trans h1 (Nat.mul_le_mul_left _ h3))

/-- **Any length-linear rewriting that keeps the value on each length** (advice fixing, wrappers). -/
theorem ind_restr {F : Type} (ev : F → List Bool → Bool) (len : F → Nat) (r : F → F) (k : Nat)
    (hlen : ∀ f, len (r f) ≤ (k + 1) * len f + (k + 1)) (L L' : Lang)
    (hev : ∀ n f, (∀ x : List Bool, x.length = n → ev f x = L x) → ∀ x : List Bool, x.length = n → ev (r f) x = L' x)
    (hL : InD ev len L) : InD ev len L' :=
  match hL with
  | ⟨e, he⟩ => ⟨(k + 1) * e + (k + 1), fun n => match he n with
    | ⟨f, hf, hv⟩ => ⟨r f, Nat.le_trans (hlen f) (mul_bnd n e k _ hf), hev n f hv⟩⟩

end LibAccMagInAccD

#print axioms LibAccMagInAccD.one_le_pw
#print axioms LibAccMagInAccD.pw_le_add
#print axioms LibAccMagInAccD.bnd_mono
#print axioms LibAccMagInAccD.ind_congr
#print axioms LibAccMagInAccD.add_bnd
#print axioms LibAccMagInAccD.ind_neg
#print axioms LibAccMagInAccD.mul_bnd
#print axioms LibAccMagInAccD.ind_restr
