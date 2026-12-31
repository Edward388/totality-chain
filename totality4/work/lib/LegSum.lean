/-
  lib/LegSum.lean — T46 shared library, cycle 32: bijective reindexing and Σ_a (a/p) = 0.

    indK K b                    indicator value in the semiring K (1 / 0)
    OneHotK K l z               Σ_{h∈l} [h = z] = 1 (in K)
    pickK                       Σ_{g∈l} [g = z]·f g = f z
    reindex_bij                 if σ, τ are mutually inverse and l contains every element once then Σ_{x∈l} f(σ x) = Σ_{x∈l} f x
    allZN, onehot_allZN         the list of all elements of 𝔽_p [mk 0, …, mk (p−1)] contains each element once
    leg_sum_zero                Σ_{a∈𝔽_p} (a/p) = 0          (integer sum; p = 2m + 3 prime)
  Proof: reindexing a ↦ g a by a nonresidue g (cycle 31) gives Σ = (g/p) Σ = −Σ.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NonRes
import lib.GroupSum

namespace LibLegSum
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg

section Bij
variable {R : Type} (K : CSemi R) {A : Type} [DecidableEq A]

def indK (b : Bool) : R := cond b K.one K.zero

def OneHotK (l : List A) (z : A) : Prop := sum K (fun h => indK K (decide (h = z))) l = K.one

theorem indK_mul (f : A → R) (z g : A) :
    K.mul (indK K (decide (g = z))) (f g) = K.mul (indK K (decide (g = z))) (f z) := by
  cases h : decide (g = z) with
  | false => show K.mul K.zero (f g) = K.mul K.zero (f z); rw [K.zero_mul, K.zero_mul]
  | true => rw [of_decide_eq_true h]

theorem pickK (l : List A) (z : A) (hz : OneHotK K l z) (f : A → R) :
    sum K (fun g => K.mul (indK K (decide (g = z))) (f g)) l = f z := by
  rw [sum_ext K _ _ (indK_mul K f z), ← sum_mul K (f z)]
  unfold OneHotK at hz
  rw [hz, K.one_mul]

/-- **Bijective reindexing.** -/
theorem reindex_bij (l : List A) (hall : ∀ z, OneHotK K l z) (σ τ : A → A)
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) (f : A → R) :
    sum K (fun x => f (σ x)) l = sum K f l := by
  have e1 : sum K (fun x => f (σ x)) l = sum K (fun x => sum K (fun y => K.mul (indK K (decide (y = σ x))) (f y)) l) l :=
    sum_ext K _ _ (fun x => (pickK K l (σ x) (hall _) f).symm) l
  rw [e1, sum_swap]
  apply sum_ext K
  intro y
  have e2 : ∀ x, K.mul (indK K (decide (y = σ x))) (f y) = K.mul (indK K (decide (x = τ y))) (f y) := by
    intro x
    rw [LibGS.decide_congr (p := y = σ x) (q := x = τ y)
      (fun e => by rw [e, hτσ]) (fun e => by rw [e, hστ])]
  rw [sum_ext K _ _ e2, ← sum_mul K (f y)]
  have := hall (τ y)
  unfold OneHotK at this
  rw [this, K.one_mul]

end Bij

/-! ## All elements of 𝔽_p -/

variable (m : Nat)

def allZN : List (ZN (k m)) := (rng (k m + 1)).map (mk (k m))

theorem onehot_rng {R : Type} (K : CSemi R) (v : Nat) : ∀ n, v < n →
    sum K (fun i => indK K (decide (i = v))) (rng n) = K.one
  | 0, h => absurd h (Nat.not_lt_zero v)
  | n + 1, h => by
    rw [sum_rng_succ]
    cases Nat.lt_or_ge v n with
    | inl hlt =>
      rw [onehot_rng K v n hlt]
      have : decide (n = v) = false := decide_eq_false (fun e => Nat.lt_irrefl v (e ▸ hlt))
      rw [this]; show K.add K.one K.zero = K.one; exact add_zero' K _
    | inr hge =>
      have hv : v = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      have z : sum K (fun i => indK K (decide (i = v))) (rng n) = K.zero := by
        have : ∀ i, i ∈ rng n → indK K (decide (i = v)) = K.zero := by
          intro i hi
          have hin : i < n := LibBinom.mem_rng hi
          have : decide (i = v) = false := decide_eq_false (fun e => by
            rw [e, hv] at hin; exact Nat.lt_irrefl n hin)
          rw [this]; rfl
        rw [sum_ext_mem K _ (fun _ => K.zero) _ this]; exact sum_zero K _
      rw [z, hv]
      show K.add K.zero (indK K (decide (n = n))) = K.one
      rw [decide_eq_true rfl, K.zero_add]; rfl

theorem onehot_allZN {R : Type} (K : CSemi R) (x : ZN (k m)) : OneHotK K (allZN m) x := by
  unfold OneHotK allZN
  rw [sum_map]
  have : ∀ i, i ∈ rng (k m + 1) → indK K (decide (mk (k m) i = x)) = indK K (decide (i = x.val)) := by
    intro i hi
    have hip := LibBinom.mem_rng hi
    rw [LibGS.decide_congr (p := mk (k m) i = x) (q := i = x.val)
      (fun e => by rw [← e]; exact (md_of_lt (pos (k m)) hip).symm)
      (fun e => by rw [e]; exact mk_val (k m) x)]
  rw [sum_ext_mem K _ _ _ this]
  exact onehot_rng K x.val (k m + 1) x.property

/-! ## Σ (a/p) = 0 -/

/-- **Σ_a (a/p) = 0.** -/
theorem leg_sum_zero (hp : Prime1 (k m)) :
    sum (toSemi LibInt.intR) (leg m) (allZN m) = 0 := by
  let F := znR (k m)
  obtain ⟨g, hg0, hg⟩ := LibNonRes.nonres_exists m hp
  obtain ⟨gi, hgi⟩ := zp_inv (k m) hp g hg0
  have hgi' : F.mul gi g = F.one := by rw [F.mul_comm]; exact hgi
  have hst : ∀ x, F.mul g (F.mul gi x) = x := by
    intro x; rw [← F.mul_assoc, hgi, F.one_mul]
  have hts : ∀ x, F.mul gi (F.mul g x) = x := by
    intro x; rw [← F.mul_assoc, hgi', F.one_mul]
  let S := sum (toSemi LibInt.intR) (leg m) (allZN m)
  have hre := reindex_bij (toSemi LibInt.intR) (allZN m) (onehot_allZN m _) (F.mul g) (F.mul gi) hst hts (leg m)
  have hlg : leg m g = -1 := leg_neg m hg0 hg
  have e : sum (toSemi LibInt.intR) (fun x => leg m (F.mul g x)) (allZN m) = -S := by
    rw [sum_ext (toSemi LibInt.intR) _ _ (fun x => leg_mul m hp g x)]
    show sum (toSemi LibInt.intR) (fun x => (toSemi LibInt.intR).mul (leg m g) (leg m x)) (allZN m) = -S
    rw [← mul_sum, hlg]
    show (-1 : Int) * S = -S
    lib_int
  rw [hre] at e
  -- S = −S ⇒ 2·S = 0 ⇒ S = 0
  have h2 : (2 : Int) * S = 0 := by
    have : (2 : Int) * S = S - -S := by lib_int
    rw [this]
    show S - -S = 0
    have e' : S = -S := e
    calc S - -S = S - S := by rw [← e']
      _ = 0 := by lib_int
  cases LibInt.int_noZD 2 S h2 with
  | inl h => exact absurd h (by decide)
  | inr h => exact h

end LibLegSum

#print axioms LibLegSum.reindex_bij
#print axioms LibLegSum.onehot_allZN
#print axioms LibLegSum.leg_sum_zero

#print axioms LibLegSum.indK_mul
#print axioms LibLegSum.pickK
#print axioms LibLegSum.onehot_rng
