/-
  lib/LDLCheck.lean — T46 shared library: a Boolean checker for rational LDLᵀ certificates (agent3 T45C-g1). For
  n × n rational matrices given as functions, chk n M L D = true when M_ij = Σ_k L_ik D_k L_jk for all i, j < n
  (exact equality of reduced fractions) and every D_k ≥ 0; then cᵀ M c ≥ 0 in ratO for every rational vector c.
    eqQ_sound, nnQ_sound      the Boolean tests are sound
    allN, allN_sound          bounded ∀ as a Boolean
    chk_sound                 chk n M L D = true ⇒ ∀ c, 0 ≤ cᵀ M c
    demo                      M = [[2,1],[1,2]] = L D Lᵀ with L = [[1,0],[1/2,1]], D = (2, 3/2), checked by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm
import lib.PosORing

namespace LibLDLCheck
open DetChain LibRing YMChain LibRat LibLDLForm LibPosORing LibRatORing

def eqQ (x y : Q) : Bool := decide (x.num = y.num) && decide (x.den = y.den)

theorem eqQ_sound (x y : Q) (h : eqQ x y = true) : x = y := by
  cases h1 : decide (x.num = y.num) with
  | false => rw [eqQ, h1] at h; exact Bool.noConfusion h
  | true =>
    cases h2 : decide (x.den = y.den) with
    | false => rw [eqQ, h1, h2] at h; exact Bool.noConfusion h
    | true => exact Q_ext (of_decide_eq_true h1) (of_decide_eq_true h2)

def nnQ (x : Q) : Bool :=
  match x.num with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem nnQ_sound (x : Q) (h : nnQ x = true) : ratO.le ratR.zero x := by
  have hx : NN x := by
    unfold nnQ at h
    cases e : x.num with
    | ofNat k => exact ⟨k, e⟩
    | negSucc k => rw [e] at h; exact Bool.noConfusion h
  show ratPos.nn (ratR.add x (ratR.neg ratR.zero))
  exact LibPosORing.nn_eq ratR ratPos (show x = ratR.add x (ratR.neg ratR.zero) by lib_ring) hx

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => allN f m && f m

theorem allN_sound (f : Nat → Bool) : ∀ m, allN f m = true → ∀ k, k < m → f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, h, k, hk => by
    cases h1 : allN f m with
    | false => rw [allN, h1] at h; exact Bool.noConfusion h
    | true =>
      cases h2 : f m with
      | false => rw [allN, h1, h2] at h; exact Bool.noConfusion h
      | true =>
        cases Nat.lt_or_ge k m with
        | inl hlt => exact allN_sound f m h1 k hlt
        | inr hge =>
          have : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
          rw [this]; exact h2

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-- the certificate checker. -/
def chk (n : Nat) (M L : Nat → Nat → Q) (D : Nat → Q) : Bool :=
  allN (fun i => allN (fun j => eqQ (M i j) (ns ratR (fun k => ratR.mul (L i k) (ratR.mul (D k) (L j k))) n)) n) n
    && allN (fun k => nnQ (D k)) n

/-- **a checked rational LDLᵀ certificate makes the form nonnegative.** -/
theorem chk_sound (n : Nat) (M L : Nat → Nat → Q) (D : Nat → Q) (h : chk n M L D = true) (c : Nat → Q) :
    ratO.le ratR.zero (qf ratR n M c) := by
  have h1 := and_left h
  have h2 := and_right h
  refine qf_nonneg ratR ratO n M L D (fun i j hi hj => ?_) (fun k hk => nnQ_sound _ (allN_sound _ n h2 k hk)) c
  exact eqQ_sound _ _ (allN_sound _ n (allN_sound _ n h1 i hi) j hj)

/-- a rational literal n/(d+1). -/
def mkQ (n : Int) (d : Nat) : Q := normQ n (d + 1) (Nat.succ_pos d)

def dM : Nat → Nat → Q
  | 0, 0 => mkQ 2 0
  | 1, 1 => mkQ 2 0
  | _, _ => mkQ 1 0

def dL : Nat → Nat → Q
  | 0, 0 => mkQ 1 0
  | 1, 0 => mkQ 1 1
  | 1, 1 => mkQ 1 0
  | _, _ => mkQ 0 0

def dD : Nat → Q
  | 0 => mkQ 2 0
  | _ => mkQ 3 1

theorem demo_chk : chk 2 dM dL dD = true := by decide

/-- 2x² + 2xy + 2y² ≥ 0 for all rationals, by a checked certificate. -/
theorem demo (c : Nat → Q) : ratO.le ratR.zero (qf ratR 2 dM c) := chk_sound 2 dM dL dD demo_chk c

end LibLDLCheck

#print axioms LibLDLCheck.eqQ_sound
#print axioms LibLDLCheck.nnQ_sound
#print axioms LibLDLCheck.allN_sound
#print axioms LibLDLCheck.and_left
#print axioms LibLDLCheck.and_right
#print axioms LibLDLCheck.chk_sound
#print axioms LibLDLCheck.demo_chk
#print axioms LibLDLCheck.demo
