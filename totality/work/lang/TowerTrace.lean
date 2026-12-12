/-
  lang/TowerTrace — T43, cycle 141: y² = x³ − x over every field 𝔽_{p^(2^k)}, k ≥ 1, of the tower.

    M, keyT, keyT_lt, keyT_inj   an injective order key on every level (base-M digits)
    iE, iE_sq                    i = (√n)^h in F[√n]: i² = n^h = −1, for any F and non-residue n
    tower_trace                  over level k + 1: −Σ χ(z³ − z) = 2A with A + Bi primary, A² + B² = |𝔽|   (FinPrimary)
  So the Frobenius trace of the CM curve over 𝔽_{p^(2^k)} is 2 Re of a primary Gaussian integer of norm p^(2^k) — Hasse's
  bound and the CM shape at every level of the tower.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.FieldTower
import lang.FinPrimary
import lang.Fp2Count

namespace TowerTrace

open FTAChain ZMod YMChain FiniteRecChain FinField FieldTower Quad

def M (m : Nat) : Nat → Nat
  | 0 => 2 * m + 1 + 1 + 1
  | k + 1 => M m k * M m k

def keyT (m : Nat) : (k : Nat) → T m k → Nat
  | 0, x => x.val
  | k + 1, x => keyT m k x.1 * M m k + keyT m k x.2

theorem keyT_lt (m : Nat) : ∀ k (x : T m k), keyT m k x < M m k
  | 0, x => x.property
  | k + 1, x => by
    show keyT m k x.1 * M m k + keyT m k x.2 < M m k * M m k
    have h1 := keyT_lt m k x.1
    have h2 := keyT_lt m k x.2
    calc keyT m k x.1 * M m k + keyT m k x.2 < keyT m k x.1 * M m k + M m k := Nat.add_lt_add_left h2 _
      _ = (keyT m k x.1 + 1) * M m k := by rw [Nat.succ_mul]
      _ ≤ M m k * M m k := Nat.mul_le_mul_right _ h1

theorem keyT_inj (m : Nat) : ∀ k (x y : T m k), keyT m k x = keyT m k y → x = y
  | 0, _, _, h => Subtype.ext h
  | k + 1, x, y, h =>
    match Fp2Count.divmod_unique (M m k) _ _ _ _ (keyT_lt m k x.2) (keyT_lt m k y.2) h with
    | ⟨h1, h2⟩ => Prod.ext (keyT_inj m k x.1 y.1 h1) (keyT_inj m k x.2 y.2 h2)

section IE
variable {R : Type} [DecidableEq R] (F : FF R) (n : R)

def iE : R × R := Frobenius.pw (quad F.K n) (F.K.zero, F.K.one) F.h

theorem iE_sq (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) :
    (quad F.K n).mul (iE F n) (iE F n) = (quad F.K n).neg (quad F.K n).one := by
  unfold iE
  rw [← Frobenius.pw_mul]
  have e : (quad F.K n).mul (F.K.zero, F.K.one) (F.K.zero, F.K.one) = (n, F.K.zero) := by
    apply Prod.ext
    · show F.K.add (F.K.mul F.K.zero F.K.zero) (F.K.mul n (F.K.mul F.K.one F.K.one)) = n; lib_ring
    · show F.K.add (F.K.mul F.K.zero F.K.one) (F.K.mul F.K.one F.K.zero) = F.K.zero; lib_ring
  have hpe : ∀ a : R, ∀ e, Frobenius.pw (quad F.K n) (a, F.K.zero) e = (Frobenius.pw F.K a e, F.K.zero) := by
    intro a e
    induction e with
    | zero => rfl
    | succ e ih =>
      show (quad F.K n).mul (Frobenius.pw (quad F.K n) (a, F.K.zero) e) (a, F.K.zero) = _
      rw [ih]
      apply Prod.ext
      · show F.K.add (F.K.mul (Frobenius.pw F.K a e) a) (F.K.mul n (F.K.mul F.K.zero F.K.zero)) = F.K.mul (Frobenius.pw F.K a e) a; lib_ring
      · show F.K.add (F.K.mul (Frobenius.pw F.K a e) F.K.zero) (F.K.mul F.K.zero a) = F.K.zero; lib_ring
  have hm1 : Frobenius.pw F.K n F.h = F.K.neg F.K.one := by
    cases F.euler_pm n hn0 with
    | inl h => exact absurd h hnr
    | inr h => exact h
  rw [e, hpe, hm1]
  apply Prod.ext
  · rfl
  · show F.K.zero = F.K.neg F.K.zero; exact (DetChain.neg_unique F.K _ _ (F.K.zero_add _))

end IE

/-- **y² = x³ − x over F[√n]** (any FF F with an injective key bounded by M, n a non-residue): a = 2 Re π, π primary of
    norm |F[√n]|. Applied level by level this covers the whole tower. -/
theorem quad_trace {R : Type} [DecidableEq R] (F : FF R) (n : R) (j : Nat) (hj : F.h = j + 1)
    (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one)
    (key : R → Nat) (Mb : Nat) (hlt : ∀ x, key x < Mb) (hkey : ∀ x y, key x = key y → x = y) :
    ∃ a b : Int, a * a + b * b = Int.ofNat (2 * (QuadExt.quadExt F n j hj hn0 hnr).h + 1) ∧ GaussInt.Primary ⟨a, b⟩ ∧
      -sumK LibInt.intR (fun x => FinField.chi (QuadExt.quadExt F n j hj hn0 hnr) (FinSign.f (QuadExt.quadExt F n j hj hn0 hnr) x))
        (QuadExt.quadExt F n j hj hn0 hnr).els = 2 * a :=
  FinPrimary.fin_ap_primary (QuadExt.quadExt F n j hj hn0 hnr)
    (fun x => key x.1 * Mb + key x.2)
    (fun x y h => match Fp2Count.divmod_unique Mb _ _ _ _ (hlt x.2) (hlt y.2) h with
      | ⟨h1, h2⟩ => Prod.ext (hkey _ _ h1) (hkey _ _ h2))
    (iE F n) (iE_sq F n hn0 hnr)

end TowerTrace

#print axioms TowerTrace.M
#print axioms TowerTrace.keyT
#print axioms TowerTrace.keyT_lt
#print axioms TowerTrace.keyT_inj
#print axioms TowerTrace.iE
#print axioms TowerTrace.iE_sq
#print axioms TowerTrace.quad_trace
