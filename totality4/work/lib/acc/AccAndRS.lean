/-
  lib/acc/AccAndRS.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): the probabilistic AND as
  NOT ∘ OR ∘ NOT. For t coefficient vectors a^1 … a^t,
      andRS k ys as = Π_s (1 - (a^s · (1 - y))^(p-1))       (p = k + 1 prime)
  has balanced residue mod p equal to [no round fires on the negated inputs]. It is right on an all-true input
  (andRS_true) and wrong on another input exactly on the tuples counted by AccRSRounds for the negated input.
    linN ys a       Σ_i a_i (1 - y_i)          (evalI_linN: dotB of the negated 0/1 point)
    andRS_val       bmod p (andRS at the point) = !anyR p (negated x) as
    andRS_true      every y true ⇒ value 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrRS

namespace LibAccAndRS
open LibMod LibInt LibZp LibAccMultilin LibAccFermatInd LibAccBMod LibAccEvalI LibAccGateI LibAccRSCount LibAccOrRS

/-- Σ_i a_i (1 - y_i). -/
def linN : List Nat → List Nat → List (Int × List Nat)
  | [], _ => []
  | y :: ys, a => scI (Int.ofNat (hd a)) (constI 1 ++ scI (-1) (varI y)) ++ linN ys (tl a)

/-- the negated assignment. -/
def nb (b : Nat → Bool) (i : Nat) : Bool := !b i

theorem evalI_linN (b : Nat → Bool) : ∀ (ys : List Nat) (a : List Nat),
    evalI (linN ys a) (vB b) = Int.ofNat (dotB (lB (nb b) ys) a)
  | [], _ => rfl
  | y :: ys, a => by
    show evalI (scI (Int.ofNat (hd a)) (constI 1 ++ scI (-1) (varI y)) ++ linN ys (tl a)) (vB b) =
      Int.ofNat (cond (!b y) (hd a) 0 + dotB (lB (nb b) ys) (tl a))
    rw [evalI_app, evalI_scI, evalI_app, evalI_constI, evalI_scI, evalI_varI, evalI_linN b ys (tl a)]
    unfold vB
    cases b y
    · show Int.ofNat (hd a) * (1 + -1 * 0) + Int.ofNat (dotB (lB (nb b) ys) (tl a)) =
        Int.ofNat (hd a) + Int.ofNat (dotB (lB (nb b) ys) (tl a)); lib_int
    · show Int.ofNat (hd a) * (1 + -1 * 1) + Int.ofNat (dotB (lB (nb b) ys) (tl a)) =
        0 + Int.ofNat (dotB (lB (nb b) ys) (tl a)); lib_int

/-- **The probabilistic AND polynomial.** -/
def andRS (k : Nat) (ys : List Nat) : List (List Nat) → List (Int × List Nat)
  | [] => constI 1
  | a :: as => mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as)

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
theorem roundN_cong (ys : List Nat) (b : Nat → Bool) (a : List Nat) :
    CongM (Int.ofNat (k + 1)) (evalI (powI (linN ys a) k) (vB b)) (bInt (modB (k + 1) (dotB (lB (nb b) ys) a))) := by
  rw [evalI_powI, evalI_linN, ← ofNat_pow]
  have h1 := cong_md (k + 1) (dotB (lB (nb b) ys) a ^ k)
  rw [fermat_ind hk hp, ofNat_bI] at h1
  exact h1

include hk hp in
theorem andRS_cong (ys : List Nat) (b : Nat → Bool) : ∀ as,
    CongM (Int.ofNat (k + 1)) (evalI (andRS k ys as) (vB b)) (bInt (!anyR (k + 1) (lB (nb b) ys) as))
  | [] => by
    show CongM _ (evalI (constI 1) (vB b)) (bInt (!false))
    rw [evalI_constI]; exact cong_refl _ 1
  | a :: as => by
    show CongM _ (evalI (mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as)) (vB b))
      (bInt (!(modB (k + 1) (dotB (lB (nb b) ys) a) || anyR (k + 1) (lB (nb b) ys) as)))
    rw [evalI_mulI, evalI_app, evalI_constI, evalI_scI, bnot_or']
    exact cong_mul (cong_add (cong_refl _ 1) (cong_mul (cong_refl _ (-1)) (roundN_cong hk hp ys b a)))
      (andRS_cong ys b as)

include hk hp in
/-- **Value of the probabilistic AND polynomial.** -/
theorem andRS_val (ys : List Nat) (as : List (List Nat)) (b : Nat → Bool) :
    bmod (k + 1) (evalI (andRS k ys as) (vB b)) = bInt (!anyR (k + 1) (lB (nb b) ys) as) :=
  match andRS_cong hk hp ys b as with
  | ⟨t, ht⟩ => by rw [ht, bmod_add_mul (Nat.succ_pos k), bmod_bInt hk]

include hk hp in
/-- **All-true input: the AND polynomial gives 1.** -/
theorem andRS_true (ys : List Nat) (as : List (List Nat)) (b : Nat → Bool) (h : anyT (lB (nb b) ys) = false) :
    bmod (k + 1) (evalI (andRS k ys as) (vB b)) = 1 := by
  rw [andRS_val hk hp, anyR_zero (Nat.succ_pos k) _ h]; rfl

end

end LibAccAndRS

#print axioms LibAccAndRS.evalI_linN
#print axioms LibAccAndRS.andRS_cong
#print axioms LibAccAndRS.andRS_val
#print axioms LibAccAndRS.andRS_true

#print axioms LibAccAndRS.roundN_cong
