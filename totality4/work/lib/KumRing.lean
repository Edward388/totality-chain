/-
  lib/KumRing.lean — T46 shared library (G1565): the ring R[x]/(x^r − c), r = N + 1, over any commutative ring
  (elements are the r coefficients, as in LibTPoly, without funext).

    coeff_zero     coeff N A k = 0 for k > N
    shN            r-fold shift;  cv_shN_hi / cv_shN_lo
    cv_supp        f i = 0 (i ≥ a), g j = 0 (j ≥ b), k + 1 ≥ a + b ⇒ (f ∗ g)(k) = 0
    red3           the reduction lemma: reducing f ∗ g first and multiplying by h equals reducing f ∗ g ∗ h
                   with the weights 1, c, c²
    kmul           product:  (A·B)_k = (A ∗ B)_k + c·(A ∗ B)_{k+r}
    kumR N c       CRing (TP R N) with the product kmul
    coeff_kmul     coefficients of a product
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPoly

namespace LibKumRing
open DetChain LibRing LibNewton LibCvAlg LibTPoly

variable {R : Type} (K : CRing R)

theorem coeff_zero : ∀ (N : Nat) (A : TP R N) (k : Nat), N < k → coeff K N A k = K.zero
  | 0, _, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _, _ + 1, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, A, k + 1, h => coeff_zero N A.2 k (Nat.lt_of_succ_lt_succ h)

/-- r-fold shift: shN r f (i + r) = f i, zero below r. -/
def shN : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | r + 1, f => sh K (shN r f)

theorem shN_hi : ∀ (r : Nat) (f : Nat → R) (j : Nat), shN K r f (j + r) = f j
  | 0, _, _ => rfl
  | r + 1, f, j => shN_hi r f j

theorem shN_lo : ∀ (r : Nat) (f : Nat → R) (i : Nat), i < r → shN K r f i = K.zero
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | r + 1, f, i + 1, h => shN_lo r f i (Nat.lt_of_succ_lt_succ h)

theorem cv_shN_hi : ∀ (r : Nat) (f g : Nat → R) (k : Nat), cv K (shN K r f) g (k + r) = cv K f g k
  | 0, _, _, _ => rfl
  | r + 1, f, g, k => by
    show cv K (sh K (shN K r f)) g ((k + r) + 1) = cv K f g k
    rw [cv_sh_l]; exact cv_shN_hi r f g k

theorem cv_shN_lo : ∀ (r : Nat) (f g : Nat → R) (k : Nat), k < r → cv K (shN K r f) g k = K.zero
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, f, g, 0, _ => cv_sh_l0 K _ g
  | r + 1, f, g, k + 1, h => by
    show cv K (sh K (shN K r f)) g (k + 1) = K.zero
    rw [cv_sh_l]; exact cv_shN_lo r f g k (Nat.lt_of_succ_lt_succ h)

theorem cv_zero_f (f g : Nat → R) (hf : ∀ i, f i = K.zero) (k : Nat) : cv K f g k = K.zero := by
  rw [cv_ext K k f (fun _ => K.zero) g g hf (fun _ => rfl)]; exact cv_zero_l K k g

theorem b_le {a b m : Nat} (h : a + 1 + b ≤ m + 1) : b ≤ m :=
  Nat.le_of_succ_le_succ (Nat.le_trans (show b + 1 ≤ a + 1 + b by rw [show a + 1 + b = (b + 1) + a by lib_nat]; exact Nat.le_add_right _ _) h)

theorem ab_le {a b m : Nat} (h : a + 1 + b ≤ m + 1) : a + b ≤ m :=
  Nat.le_of_succ_le_succ (show a + b + 1 ≤ m + 1 by rw [show a + b + 1 = a + 1 + b by lib_nat]; exact h)

/-- **Support of a convolution.** -/
theorem cv_supp : ∀ (k a b : Nat) (f g : Nat → R), (∀ i, a ≤ i → f i = K.zero) → (∀ j, b ≤ j → g j = K.zero) →
    a + b ≤ k + 1 → cv K f g k = K.zero
  | k, 0, _, f, g, hf, _, _ => cv_zero_f K f g (fun i => hf i (Nat.zero_le i)) k
  | 0, a + 1, b, f, g, _, hg, h => by
    show K.mul (f 0) (g 0) = K.zero
    rw [hg 0 (b_le h)]; generalize f 0 = x; lib_ring
  | k + 1, a + 1, b, f, g, hf, hg, h => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) = K.zero
    rw [hg (k + 1) (b_le h), cv_supp k a b (fun i => f (i + 1)) g (fun i hi => hf (i + 1) (Nat.succ_le_succ hi)) hg (ab_le h)]
    generalize f 0 = x; lib_ring

theorem le_split : ∀ (r i : Nat), r ≤ i → ∃ j, i = j + r
  | 0, i, _ => ⟨i, rfl⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | r + 1, i + 1, h => match le_split r i (Nat.le_of_succ_le_succ h) with
    | ⟨j, hj⟩ => ⟨j, by rw [hj]; rfl⟩

/-- reduction of a coefficient sequence modulo x^r − c (one wrap) -/
def red (N : Nat) (c : R) (h : Nat → R) (k : Nat) : R := K.add (h k) (K.mul c (h (k + (N + 1))))

def lowP (N : Nat) (h : Nat → R) : Nat → R := coeff K N (build N h)
def upP (N : Nat) (h : Nat → R) (i : Nat) : R := h (i + (N + 1))

theorem two_le {N k : Nat} : (N + 1) + (N + 1) ≤ k + (N + 1) + (N + 1) + 1 := by
  rw [show k + (N + 1) + (N + 1) + 1 = ((N + 1) + (N + 1)) + (k + 1) by lib_nat]; exact Nat.le_add_right _ _

/-- **Reduction lemma.** If h vanishes from degree 2r − 1 on and H from degree r on, then for k < r:
    red (red(h) ∗ H)(k) = (h ∗ H)(k) + c·(h ∗ H)(k + r) + c²·(h ∗ H)(k + 2r). -/
theorem red3 (N : Nat) (c : R) (h H : Nat → R) (hh : ∀ i, (N + 1) + (N + 1) ≤ i + 1 → h i = K.zero)
    (hH : ∀ i, N + 1 ≤ i → H i = K.zero) (k : Nat) (hk : k ≤ N) :
    red K N c (cv K (coeff K N (build N (red K N c h))) H) k
      = K.add (cv K h H k) (K.add (K.mul c (cv K h H (k + (N + 1)))) (K.mul (K.mul c c) (cv K h H (k + (N + 1) + (N + 1))))) := by
  have hL0 : ∀ i, N + 1 ≤ i → lowP K N h i = K.zero := fun i hi => coeff_zero K N _ i hi
  have hU0 : ∀ i, N + 1 ≤ i → upP N h i = K.zero := fun i hi =>
    hh (i + (N + 1)) (Nat.le_trans (Nat.add_le_add_right hi (N + 1)) (Nat.le_succ _))
  have f1 : ∀ i, coeff K N (build N (red K N c h)) i = K.add (lowP K N h i) (K.mul c (upP N h i)) := fun i => by
    cases Nat.lt_or_ge N i with
    | inl hi =>
      rw [coeff_zero K N _ i hi, hL0 i hi, hU0 i hi]; lib_ring
    | inr hi =>
      show coeff K N (build N (red K N c h)) i = K.add (coeff K N (build N h) i) (K.mul c (h (i + (N + 1))))
      rw [coeff_build K N _ i hi, coeff_build K N h i hi]; rfl
  have f2 : ∀ i, h i = K.add (lowP K N h i) (shN K (N + 1) (upP N h) i) := fun i => by
    cases Nat.lt_or_ge N i with
    | inl hi =>
      obtain ⟨j, hj⟩ := le_split (N + 1) i hi
      rw [hL0 i hi, hj, shN_hi]; show h (j + (N + 1)) = K.add K.zero (h (j + (N + 1))); lib_ring
    | inr hi =>
      show h i = K.add (coeff K N (build N h) i) _
      rw [coeff_build K N h i hi, shN_lo K (N + 1) _ i (Nat.lt_succ_of_le hi)]; lib_ring
  have eg : ∀ m, cv K (coeff K N (build N (red K N c h))) H m = K.add (cv K (lowP K N h) H m) (K.mul c (cv K (upP N h) H m)) := fun m => by
    rw [cv_ext K m _ (fun i => K.add (lowP K N h i) (K.mul c (upP N h i))) H H f1 (fun _ => rfl), cv_add_l, cv_smul_l]
  have eh : ∀ m, cv K h H m = K.add (cv K (lowP K N h) H m) (cv K (shN K (N + 1) (upP N h)) H m) := fun m => by
    rw [cv_ext K m h (fun i => K.add (lowP K N h i) (shN K (N + 1) (upP N h) i)) H H f2 (fun _ => rfl), cv_add_l]
  have s0 := cv_shN_lo K (N + 1) (upP N h) H k (Nat.lt_succ_of_le hk)
  have s1 := cv_shN_hi K (N + 1) (upP N h) H k
  have s2 := cv_shN_hi K (N + 1) (upP N h) H (k + (N + 1))
  have z := cv_supp K (k + (N + 1) + (N + 1)) (N + 1) (N + 1) (lowP K N h) H hL0 hH two_le
  show K.add (cv K (coeff K N (build N (red K N c h))) H k) (K.mul c (cv K (coeff K N (build N (red K N c h))) H (k + (N + 1)))) = _
  rw [eg k, eg (k + (N + 1)), eh k, eh (k + (N + 1)), eh (k + (N + 1) + (N + 1)), s0, s1, s2, z]
  lib_ring

/-- product in R[x]/(x^r − c) -/
def kmul (N : Nat) (c : R) (A B : TP R N) : TP R N := build N (red K N c (cv K (coeff K N A) (coeff K N B)))

theorem supp2 (N : Nat) (A B : TP R N) : ∀ i, (N + 1) + (N + 1) ≤ i + 1 → cv K (coeff K N A) (coeff K N B) i = K.zero :=
  fun i hi => cv_supp K i (N + 1) (N + 1) _ _ (coeff_zero K N A) (coeff_zero K N B) hi

theorem assoc_comm (m : Nat) (f g h : Nat → R) : cv K (cv K f g) h m = cv K (cv K g h) f m :=
  (cv_assoc K m f g h).trans (cv_comm K m f _)

/-- **The ring R[x]/(x^r − c)**, r = N + 1. -/
def kumR (N : Nat) (c : R) : CRing (TP R N) where
  add A B := build N (fun k => K.add (coeff K N A k) (coeff K N B k))
  mul A B := kmul K N c A B
  neg A := build N (fun k => K.neg (coeff K N A k))
  zero := build N (fun _ => K.zero)
  one := build N (dl K K.one)
  add_assoc A B C := build_ext N _ _ (fun k hk => by
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]; exact K.add_assoc _ _ _)
  add_comm A B := build_ext N _ _ (fun k _ => K.add_comm _ _)
  zero_add A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k hk => by rw [coeff_build K N _ k hk]; exact K.zero_add _)) (build_coeff K N A)
  add_neg A := build_ext N _ _ (fun k hk => by rw [coeff_build K N _ k hk]; exact K.add_neg _)
  mul_assoc A B C := build_ext N _ _ (fun k hk => by
    show red K N c (cv K (coeff K N (build N (red K N c (cv K (coeff K N A) (coeff K N B))))) (coeff K N C)) k
      = red K N c (cv K (coeff K N A) (coeff K N (build N (red K N c (cv K (coeff K N B) (coeff K N C)))))) k
    have e2 : red K N c (cv K (coeff K N A) (coeff K N (build N (red K N c (cv K (coeff K N B) (coeff K N C)))))) k
        = red K N c (cv K (coeff K N (build N (red K N c (cv K (coeff K N B) (coeff K N C))))) (coeff K N A)) k := by
      unfold red; rw [cv_comm K k (coeff K N A), cv_comm K (k + (N + 1)) (coeff K N A)]
    rw [e2, red3 K N c _ _ (supp2 K N A B) (coeff_zero K N C) k hk, red3 K N c _ _ (supp2 K N B C) (coeff_zero K N A) k hk,
      assoc_comm K k, assoc_comm K (k + (N + 1)), assoc_comm K (k + (N + 1) + (N + 1))])
  mul_comm A B := build_ext N _ _ (fun k _ => by
    show red K N c (cv K (coeff K N A) (coeff K N B)) k = red K N c (cv K (coeff K N B) (coeff K N A)) k
    unfold red; rw [cv_comm K k (coeff K N A), cv_comm K (k + (N + 1)) (coeff K N A)])
  one_mul A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k hk => ?_)) (build_coeff K N A)
    have e1 : ∀ i, coeff K N (build N (dl K K.one)) i = dl K K.one i := fun i => by
      cases Nat.lt_or_ge N i with
      | inl hi =>
        rw [coeff_zero K N _ i hi]
        cases i with
        | zero => exact absurd hi (Nat.not_lt_zero _)
        | succ i => rfl
      | inr hi => exact coeff_build K N _ i hi
    have e3 : ∀ m, cv K (coeff K N (build N (dl K K.one))) (coeff K N A) m = K.mul (coeff K N A m) K.one := fun m => by
      rw [cv_ext K m _ (dl K K.one) _ (coeff K N A) e1 (fun _ => rfl), cv_comm, cv_dl_r]
    show red K N c (cv K (coeff K N (build N (dl K K.one))) (coeff K N A)) k = coeff K N A k
    unfold red
    rw [e3, e3, coeff_zero K N A (k + (N + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_left _ k))]
    lib_ring
  distrib A B C := build_ext N _ _ (fun k hk => by
    have e : ∀ i, coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k))) i = K.add (coeff K N B i) (coeff K N C i) := fun i => by
      cases Nat.lt_or_ge N i with
      | inl hi => rw [coeff_zero K N _ i hi, coeff_zero K N B i hi, coeff_zero K N C i hi]; lib_ring
      | inr hi => exact coeff_build K N _ i hi
    have e4 : ∀ m, cv K (coeff K N A) (coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k)))) m
        = K.add (cv K (coeff K N A) (coeff K N B) m) (cv K (coeff K N A) (coeff K N C) m) := fun m => by
      rw [cv_ext K m (coeff K N A) (coeff K N A) _ _ (fun _ => rfl) e, cv_add_r]
    show red K N c (cv K (coeff K N A) (coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k))))) k
      = K.add (coeff K N (build N (red K N c (cv K (coeff K N A) (coeff K N B)))) k) (coeff K N (build N (red K N c (cv K (coeff K N A) (coeff K N C)))) k)
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]
    unfold red; rw [e4, e4]; lib_ring)

theorem coeff_kmul (N : Nat) (c : R) (A B : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((kumR K N c).mul A B) k
      = K.add (cv K (coeff K N A) (coeff K N B) k) (K.mul c (cv K (coeff K N A) (coeff K N B) (k + (N + 1)))) :=
  coeff_build K N _ k hk

theorem coeff_kadd (N : Nat) (c : R) (A B : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((kumR K N c).add A B) k = K.add (coeff K N A k) (coeff K N B k) := coeff_build K N _ k hk

end LibKumRing

#print axioms LibKumRing.cv_supp
#print axioms LibKumRing.red3
#print axioms LibKumRing.kumR
#print axioms LibKumRing.coeff_kmul

#print axioms LibKumRing.coeff_zero
#print axioms LibKumRing.shN_hi
#print axioms LibKumRing.shN_lo
#print axioms LibKumRing.cv_shN_hi
#print axioms LibKumRing.cv_shN_lo
#print axioms LibKumRing.cv_zero_f
#print axioms LibKumRing.b_le
#print axioms LibKumRing.ab_le
#print axioms LibKumRing.le_split
#print axioms LibKumRing.two_le
#print axioms LibKumRing.supp2
#print axioms LibKumRing.assoc_comm
#print axioms LibKumRing.coeff_kadd
