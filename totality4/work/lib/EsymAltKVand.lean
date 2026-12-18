/-
  lib/EsymAltKVand.lean — T46 shared library: counting roots in Lambda^k (A ⊕ B) gives Vandermonde's identity.
    ln_perm      permuted lists have the same length (induction on List.Perm)
    cvn          cvn m n j a = sum over t = 0..j of C(m, a+t) C(n, j−t)
    ln_cva       ln (cva A B j a) = cvn (ln A) (ln B) j a
    vandermonde  C(ln A + ln B, k) = sum over i + j = k of C(ln A, i) C(ln B, j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKSum
import lib.EsymAltKLen
import lib.EsymProdDet

namespace LibEsymAltKVand
open DetChain LibRing LibEsymProdL LibEsymAltK LibEsymAltKSum LibEsymSymDet LibBinom

section
variable {V : Type} (K : CRing V)

theorem ln_perm {L L' : List V} (h : List.Perm L L') : ln L = ln L' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => show _ + 1 = _ + 1; rw [ih]
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def cvn (m n : Nat) : Nat → Nat → Nat
  | 0, a => C m a * C n 0
  | j + 1, a => C m a * C n (j + 1) + cvn m n j (a + 1)

theorem ln_cva (A B : List V) : ∀ (j a : Nat), ln (cva K A B j a) = cvn (ln A) (ln B) j a
  | 0, a => by
    show ln (prodList K (altk K A a) (altk K B 0)) = _
    rw [LibEsymProdDet.ln_prod, LibEsymAltKLen.ln_altk, LibEsymAltKLen.ln_altk]; rfl
  | j + 1, a => by
    show ln (prodList K (altk K A a) (altk K B (j + 1)) ++ cva K A B j (a + 1)) = _
    rw [ln_app, LibEsymProdDet.ln_prod, LibEsymAltKLen.ln_altk, LibEsymAltKLen.ln_altk, ln_cva A B j (a + 1)]; rfl

include K in
/-- **Vandermonde's identity, read off from Lambda^k (A ⊕ B).** -/
theorem vandermonde (A B : List V) (k : Nat) : C (ln A + ln B) k = cvn (ln A) (ln B) k 0 := by
  rw [← ln_app, ← LibEsymAltKLen.ln_altk K (A ++ B) k, ln_perm (altk_app K B A k), ln_cva]
end

end LibEsymAltKVand

#print axioms LibEsymAltKVand.ln_perm
#print axioms LibEsymAltKVand.ln_cva
#print axioms LibEsymAltKVand.vandermonde
