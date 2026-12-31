/-
  lib/acc/AccOrRS.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): the Razborov–Smolensky
  probabilistic OR as a gate-variable polynomial modulo a prime p = k + 1. For t coefficient vectors a^1 … a^t,
      orRS k ys as = 1 - Π_s (1 - (a^s · y)^(p-1))
  has balanced residue mod p equal to [some round has a^s · y ≢ 0 (mod p)] (anyR). It is wrong only on the tuples
  counted by AccRSRounds (allZ = 1): allZ_anyR. On an all-false input every round is 0, the right OR value (anyR_zero).
    linI ys a        Σ_i a_i y_i     (evalI_linI: value dotB of the 0/1 point)
    orRS_val         bmod p (orRS at the point) = anyR p x as
    allZ_anyR        allZ p x as = ib (!anyR p x as)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateI
import lib.acc.AccRSRounds

namespace LibAccOrRS
open LibMod LibInt LibZp LibAccMultilin LibAccFermatInd LibAccBMod LibAccEvalI LibAccGateI LibAccRSCount LibAccRSRounds

/-- Σ_i a_i y_i (a read like dotB: head, then tail). -/
def linI : List Nat → List Nat → List (Int × List Nat)
  | [], _ => []
  | y :: ys, a => scI (Int.ofNat (hd a)) (varI y) ++ linI ys (tl a)

theorem evalI_linI (b : Nat → Bool) : ∀ (ys : List Nat) (a : List Nat),
    evalI (linI ys a) (vB b) = Int.ofNat (dotB (lB b ys) a)
  | [], _ => rfl
  | y :: ys, a => by
    show evalI (scI (Int.ofNat (hd a)) (varI y) ++ linI ys (tl a)) (vB b) =
      Int.ofNat (cond (b y) (hd a) 0 + dotB (lB b ys) (tl a))
    rw [evalI_app, evalI_scI, evalI_varI, evalI_linI b ys (tl a)]
    unfold vB
    cases b y
    · show Int.ofNat (hd a) * 0 + Int.ofNat (dotB (lB b ys) (tl a)) = 0 + Int.ofNat (dotB (lB b ys) (tl a)); lib_int
    · show Int.ofNat (hd a) * 1 + Int.ofNat (dotB (lB b ys) (tl a)) =
        Int.ofNat (hd a) + Int.ofNat (dotB (lB b ys) (tl a)); lib_int

/-- one round: (a · y)^k. -/
def roundI (k : Nat) (ys a : List Nat) : List (Int × List Nat) := powI (linI ys a) k

def prodR (k : Nat) (ys : List Nat) : List (List Nat) → List (Int × List Nat)
  | [] => constI 1
  | a :: as => mulI (constI 1 ++ scI (-1) (roundI k ys a)) (prodR k ys as)

/-- **The probabilistic OR polynomial.** -/
def orRS (k : Nat) (ys : List Nat) (as : List (List Nat)) : List (Int × List Nat) :=
  constI 1 ++ scI (-1) (prodR k ys as)

/-- some round is nonzero mod p. -/
def anyR (p : Nat) (x : List Bool) : List (List Nat) → Bool
  | [] => false
  | a :: as => (modB p (dotB x a) || anyR p x as)

theorem bnot_or' (m a : Bool) : bInt (!(m || a)) = (1 + -1 * bInt m) * bInt (!a) := by
  cases m <;> cases a <;> rfl

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
theorem round_cong (ys : List Nat) (b : Nat → Bool) (a : List Nat) :
    CongM (Int.ofNat (k + 1)) (evalI (roundI k ys a) (vB b)) (bInt (modB (k + 1) (dotB (lB b ys) a))) := by
  show CongM _ (evalI (powI (linI ys a) k) (vB b)) _
  rw [evalI_powI, evalI_linI, ← ofNat_pow]
  have h1 := cong_md (k + 1) (dotB (lB b ys) a ^ k)
  rw [fermat_ind hk hp, ofNat_bI] at h1
  exact h1

include hk hp in
theorem prodR_cong (ys : List Nat) (b : Nat → Bool) : ∀ as,
    CongM (Int.ofNat (k + 1)) (evalI (prodR k ys as) (vB b)) (bInt (!anyR (k + 1) (lB b ys) as))
  | [] => by
    show CongM _ (evalI (constI 1) (vB b)) (bInt (!false))
    rw [evalI_constI]; exact cong_refl _ 1
  | a :: as => by
    show CongM _ (evalI (mulI (constI 1 ++ scI (-1) (roundI k ys a)) (prodR k ys as)) (vB b))
      (bInt (!(modB (k + 1) (dotB (lB b ys) a) || anyR (k + 1) (lB b ys) as)))
    rw [evalI_mulI, evalI_app, evalI_constI, evalI_scI, bnot_or']
    exact cong_mul (cong_add (cong_refl _ 1) (cong_mul (cong_refl _ (-1)) (round_cong hk hp ys b a)))
      (prodR_cong ys b as)

include hk hp in
/-- **Value of the probabilistic OR polynomial.** -/
theorem orRS_val (ys : List Nat) (as : List (List Nat)) (b : Nat → Bool) :
    bmod (k + 1) (evalI (orRS k ys as) (vB b)) = bInt (anyR (k + 1) (lB b ys) as) := by
  have hc : CongM (Int.ofNat (k + 1)) (evalI (orRS k ys as) (vB b)) (bInt (anyR (k + 1) (lB b ys) as)) := by
    rw [← one_sub_bnot]
    show CongM _ (evalI (constI 1 ++ scI (-1) (prodR k ys as)) (vB b)) _
    rw [evalI_app, evalI_constI, evalI_scI]
    exact cong_add (cong_refl _ 1) (cong_mul (cong_refl _ (-1)) (prodR_cong hk hp ys b as))
  match hc with
  | ⟨t, ht⟩ => rw [ht, bmod_add_mul (Nat.succ_pos k), bmod_bInt hk]

end

theorem ib_beq_modB (p d : Nat) : ib (Nat.beq (md p (0 + d)) 0) = ib (!modB p d) := by
  rw [Nat.zero_add]
  unfold modB
  generalize md p d = r
  cases r <;> rfl

/-- **Failure tuples are exactly those where no round fires.** -/
theorem allZ_anyR (p : Nat) (x : List Bool) : ∀ as, allZ p x as = ib (!anyR p x as)
  | [] => rfl
  | a :: as => by
    show ib (Nat.beq (md p (0 + dotB x a)) 0) * allZ p x as = ib (!(modB p (dotB x a) || anyR p x as))
    rw [ib_beq_modB, allZ_anyR p x as]
    cases modB p (dotB x a) <;> cases anyR p x as <;> rfl

theorem dotB_false : ∀ (x : List Bool) (a : List Nat), anyT x = false → dotB x a = 0
  | [], _, _ => rfl
  | false :: x, a, h => by
    show 0 + dotB x (tl a) = 0
    rw [dotB_false x (tl a) h]
  | true :: _, _, h => nomatch h

/-- **All-false input: no round fires** (OR value 0 is always right). -/
theorem anyR_zero {p : Nat} (hp : 0 < p) (x : List Bool) (h : anyT x = false) : ∀ as, anyR p x as = false
  | [] => rfl
  | a :: as => by
    show (modB p (dotB x a) || anyR p x as) = false
    rw [dotB_false x a h, anyR_zero hp x h as]
    unfold modB; rw [md_of_lt hp hp]; rfl

end LibAccOrRS

#print axioms LibAccOrRS.evalI_linI
#print axioms LibAccOrRS.round_cong
#print axioms LibAccOrRS.orRS_val
#print axioms LibAccOrRS.allZ_anyR
#print axioms LibAccOrRS.anyR_zero

#print axioms LibAccOrRS.bnot_or'
#print axioms LibAccOrRS.prodR_cong
#print axioms LibAccOrRS.ib_beq_modB
#print axioms LibAccOrRS.dotB_false
