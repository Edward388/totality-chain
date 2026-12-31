/-
  lib/DerivEsym.lean — T46 shared library: the derivative identity for elementary symmetric sums.

    R1 Φ l        Σ_i Φ(l without x_i)        (list recursion, like PairSumL.SS)
    R1_add, R1_smul, R1_congr, R1_one (Σ_i 1 = n)
    deriv_esym    |l| = k + m:  Σ_i e_k(l without x_i) = m·e_k(l)      (i.e. (n − k) e_k; the coefficients of f′ for f = Π(z + x_i))
    deriv_short   |l| < k:  Σ_i e_k(l without x_i) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRev
import lib.NewtonB

namespace LibDerivEsym
open DetChain LibRing LibNewton LibEsymRev

variable {R : Type} (K : CRing R)

def R1 : (List R → R) → List R → R
  | _, [] => K.zero
  | Φ, c :: l => K.add (Φ l) (R1 (fun o => Φ (c :: o)) l)

theorem R1_congr : ∀ (l : List R) (Φ Ψ : List R → R), (∀ o, Φ o = Ψ o) → R1 K Φ l = R1 K Ψ l
  | [], _, _, _ => rfl
  | c :: l, Φ, Ψ, h => by
    show K.add (Φ l) (R1 K (fun o => Φ (c :: o)) l) = K.add (Ψ l) (R1 K (fun o => Ψ (c :: o)) l)
    rw [h l, R1_congr l _ _ (fun o => h (c :: o))]

theorem R1_add : ∀ (l : List R) (Φ Ψ : List R → R), R1 K (fun o => K.add (Φ o) (Ψ o)) l = K.add (R1 K Φ l) (R1 K Ψ l)
  | [], _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | c :: l, Φ, Ψ => by
    show K.add (K.add (Φ l) (Ψ l)) (R1 K (fun o => K.add (Φ (c :: o)) (Ψ (c :: o))) l)
      = K.add (K.add (Φ l) (R1 K (fun o => Φ (c :: o)) l)) (K.add (Ψ l) (R1 K (fun o => Ψ (c :: o)) l))
    rw [R1_add l (fun o => Φ (c :: o)) (fun o => Ψ (c :: o))]; lib_ring

theorem R1_smul (a : R) : ∀ (l : List R) (Φ : List R → R), R1 K (fun o => K.mul a (Φ o)) l = K.mul a (R1 K Φ l)
  | [], _ => by show K.zero = K.mul a K.zero; lib_ring
  | c :: l, Φ => by
    show K.add (K.mul a (Φ l)) (R1 K (fun o => K.mul a (Φ (c :: o))) l) = K.mul a (K.add (Φ l) (R1 K (fun o => Φ (c :: o)) l))
    rw [R1_smul a l (fun o => Φ (c :: o))]; lib_ring

theorem R1_one : ∀ l : List R, R1 K (fun _ => K.one) l = castN K l.length
  | [] => rfl
  | c :: l => by
    show K.add K.one (R1 K (fun _ => K.one) l) = K.add K.one (castN K l.length)
    rw [R1_one l]

theorem deriv_short : ∀ (l : List R) (k : Nat), l.length < k → R1 K (fun o => esym K o k) l = K.zero
  | [], _, _ => rfl
  | c :: l, k, h => by
    show K.add (esym K l k) (R1 K (fun o => esym K (c :: o) k) l) = K.zero
    have hl : l.length < k := Nat.lt_trans (Nat.lt_succ_self _) h
    rw [LibNewtonB.esym_big K l k hl]
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      rw [R1_congr K l _ (fun o => K.add (esym K o (k + 1)) (K.mul c (esym K o k))) (fun o => esym_cons' K c o k), R1_add, R1_smul,
        deriv_short l (k + 1) hl, deriv_short l k (Nat.lt_of_succ_lt_succ h)]
      lib_ring

/-- **Σ_i e_k(l without x_i) = m·e_k(l)** for |l| = k + m. -/
theorem deriv_esym : ∀ (l : List R) (k m : Nat), l.length = k + m → R1 K (fun o => esym K o k) l = K.mul (castN K m) (esym K l k)
  | [], k, m, h => by
    show K.zero = _
    cases k with
    | zero =>
      cases m with
      | zero => show K.zero = K.mul K.zero _; lib_ring
      | succ m => exact absurd h (fun e => Nat.noConfusion e)
    | succ k => exact absurd h (fun e => Nat.noConfusion ((Nat.succ_add k m).symm.trans e.symm))
  | c :: l, 0, m, h => by
    show K.add (esym K l 0) (R1 K (fun o => esym K (c :: o) 0) l) = K.mul (castN K m) (esym K (c :: l) 0)
    rw [R1_congr K l _ (fun _ => K.one) (fun o => esym_zero K (c :: o)), R1_one, esym_zero, esym_zero]
    have hm : m = l.length + 1 := (Nat.zero_add m).symm.trans h.symm
    rw [hm]; show _ = K.mul (K.add K.one (castN K l.length)) K.one; lib_ring
  | c :: l, k + 1, m, h => by
    show K.add (esym K l (k + 1)) (R1 K (fun o => esym K (c :: o) (k + 1)) l) = K.mul (castN K m) (esym K (c :: l) (k + 1))
    have hl : l.length = k + m := Nat.succ.inj (h.trans (Nat.succ_add k m))
    rw [R1_congr K l _ (fun o => K.add (esym K o (k + 1)) (K.mul c (esym K o k))) (fun o => esym_cons' K c o k), R1_add, R1_smul,
      deriv_esym l k m hl, esym_cons']
    cases m with
    | zero =>
      rw [deriv_short K l (k + 1) (by rw [hl]; exact Nat.lt_succ_self _), LibNewtonB.esym_big K l (k + 1) (by rw [hl]; exact Nat.lt_succ_self _)]
      show K.add K.zero (K.add K.zero (K.mul c (K.mul K.zero (esym K l k)))) = K.mul K.zero (K.add K.zero (K.mul c (esym K l k)))
      lib_ring
    | succ m' =>
      rw [deriv_esym l (k + 1) m' (hl.trans (Nat.succ_add k m').symm)]
      simp only [castN]
      lib_ring

end LibDerivEsym

#print axioms LibDerivEsym.deriv_short
#print axioms LibDerivEsym.deriv_esym

#print axioms LibDerivEsym.R1_congr
#print axioms LibDerivEsym.R1_add
#print axioms LibDerivEsym.R1_smul
#print axioms LibDerivEsym.R1_one
