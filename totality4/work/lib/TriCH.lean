/-
  lib/TriCH.lean — T46 shared library, cycle 717 (G601–G604): Cayley–Hamilton for triangular matrices (product form, any n).

    Bk A k        A − A_kk I
    Pk A k        Π_{i<k} (A − A_ii I)   (multiplied on the right)
    Pk_cols       A upper triangular ⇒ the first k columns of P_k are 0
    tri_ch        P_n = 0   (triangular Cayley–Hamilton)
    unip_ch       all diagonal entries λ ⇒ (A − λI)^n = 0
    nil_pow       strictly upper triangular N ⇒ N^n = 0
  Lean 4 core only, no axioms.
-/
import lib.TraceDetApp

namespace LibTriCH
open DetChain LibRing LibSum LibMat

variable {R : Type} (K : CRing R) (n : Nat)

def Bk (A : Nat → Nat → R) (k : Nat) : Nat → Nat → R := fun i j => K.add (A i j) (K.neg (K.mul (A k k) (LibDet.idM K i j)))

def Pk (A : Nat → Nat → R) : Nat → Nat → Nat → R
  | 0 => LibDet.idM K
  | k + 1 => mmul (toSemi K) n (Pk A k) (Bk K A k)

theorem sum_zero_of (f : Nat → R) (h : ∀ l, f l = K.zero) (l : List Nat) : sum (toSemi K) f l = K.zero :=
  (sum_ext (toSemi K) f (fun _ => K.zero) h l).trans (sum_zero (toSemi K) l)

/-- **The first k columns of P_k are 0.** -/
theorem Pk_cols (A : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) :
    ∀ k, ∀ i j, j < k → Pk K n A k i j = K.zero
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, j, hj => by
    show sum (toSemi K) (fun l => K.mul (Pk K n A k i l) (Bk K A k l j)) (rng n) = K.zero
    apply sum_zero_of; intro l
    cases Nat.lt_or_ge l k with
    | inl hl => rw [Pk_cols A hA k i l hl]; generalize Bk K A k l j = b; lib_ring
    | inr hl =>
      have hjk : j ≤ k := Nat.le_of_lt_succ hj
      cases Nat.lt_or_ge j l with
      | inl hjl =>
        have hB : Bk K A k l j = K.zero := by
          show K.add (A l j) (K.neg (K.mul (A k k) (LibDet.idM K l j))) = K.zero
          rw [hA l j hjl, LibPrincMinor.idM_ne K (fun e => Nat.lt_irrefl j (by rw [e] at hjl; exact hjl))]; lib_ring
        rw [hB]; generalize Pk K n A k i l = p; lib_ring
      | inr hlj =>
        have e1 : l = k := Nat.le_antisymm (Nat.le_trans hlj hjk) hl
        have e2 : j = k := Nat.le_antisymm hjk (e1 ▸ hlj)
        have hB : Bk K A k l j = K.zero := by
          rw [e1, e2]
          show K.add (A k k) (K.neg (K.mul (A k k) (LibDet.idM K k k))) = K.zero
          rw [LibPrincMinor.idM_eq]; generalize A k k = a; lib_ring
        rw [hB]; generalize Pk K n A k i l = p; lib_ring

/-- **Triangular Cayley–Hamilton: Π_{i<n} (A − A_ii I) = 0.** -/
theorem tri_ch (A : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (i j : Nat) (hj : j < n) : Pk K n A n i j = K.zero :=
  Pk_cols K n A hA n i j hj

/-- If all diagonal entries are λ then P_k = (A − λI)^k. -/
theorem Pk_pow (A : Nat → Nat → R) (l : R) (hd : ∀ k, A k k = l) :
    ∀ k i j, Pk K n A k i j = mpow (toSemi K) n (fun a b => K.add (A a b) (K.neg (K.mul l (LibDet.idM K a b)))) k i j
  | 0, _, _ => rfl
  | k + 1, i, j => by
    show sum (toSemi K) (fun m => K.mul (Pk K n A k i m) (Bk K A k m j)) (rng n)
      = sum (toSemi K) (fun m => K.mul (mpow (toSemi K) n _ k i m) (K.add (A m j) (K.neg (K.mul l (LibDet.idM K m j))))) (rng n)
    apply sum_ext (toSemi K); intro m
    rw [Pk_pow A l hd k i m]
    show _ = K.mul _ (K.add (A m j) (K.neg (K.mul l (LibDet.idM K m j))))
    rw [show Bk K A k m j = K.add (A m j) (K.neg (K.mul (A k k) (LibDet.idM K m j))) from rfl, hd k]

/-- **(A − λI)^n = 0** (upper triangular, all diagonal entries λ). -/
theorem unip_ch (A : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (l : R) (hd : ∀ k, A k k = l) (i j : Nat) (hj : j < n) :
    mpow (toSemi K) n (fun a b => K.add (A a b) (K.neg (K.mul l (LibDet.idM K a b)))) n i j = K.zero := by
  rw [← Pk_pow K n A l hd n i j]; exact tri_ch K n A hA i j hj

/-- **Strictly upper triangular N ⇒ N^n = 0.** -/
theorem nil_pow (N : Nat → Nat → R) (hN : ∀ s t, t ≤ s → N s t = K.zero) (i j : Nat) (hj : j < n) :
    mpow (toSemi K) n N n i j = K.zero := by
  have e := unip_ch K n N (fun s t h => hN s t (Nat.le_of_lt h)) K.zero (fun k => hN k k (Nat.le_refl k)) i j hj
  rw [← e]
  have : ∀ k a b, mpow (toSemi K) n N k a b = mpow (toSemi K) n (fun a b => K.add (N a b) (K.neg (K.mul K.zero (LibDet.idM K a b)))) k a b := by
    intro k; induction k with
    | zero => intro a b; rfl
    | succ k ih =>
      intro a b
      show sum (toSemi K) (fun m => K.mul (mpow (toSemi K) n N k a m) (N m b)) (rng n) = sum (toSemi K) (fun m => K.mul (mpow (toSemi K) n _ k a m) (K.add (N m b) (K.neg (K.mul K.zero (LibDet.idM K m b))))) (rng n)
      apply sum_ext (toSemi K); intro m
      rw [ih a m]; generalize N m b = x; generalize LibDet.idM K m b = y; generalize mpow (toSemi K) n _ k a m = z; lib_ring
  exact this n i j

end LibTriCH

#print axioms LibTriCH.tri_ch
#print axioms LibTriCH.unip_ch
#print axioms LibTriCH.nil_pow

#print axioms LibTriCH.sum_zero_of
#print axioms LibTriCH.Pk_cols
#print axioms LibTriCH.Pk_pow
