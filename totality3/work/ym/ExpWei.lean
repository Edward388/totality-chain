/-
  ym/ExpWei — T45, CL1-b3 (Band0, region of BandP, step 47m-15bo): the exponential of a form against the product weight of its pivots.
  The weight of ym/PivGrid is Wi = ∏_k (1 − i p_k y_k²)₊^(M+1), y_k = x_k + a_k(later variables), x_k = c + z_k h.  E is the truncated exponential.
    av fo_S  the shifts of the pivot data D: Σ_k p_k y_k² is the form of D at the point of the grid
    sup      either Wi = 0, or i p_k y_k² ≤ 1 for all k and Wi is the product of 1 − u over a list, each number u = i p_k y_k² repeated M + 1 times
    up       **Wi E(K) ≤ c^(n(M+1)+1) E(K − s)**, s = (M+1) i Σ p_k y_k², if s ≤ K: no smallness is needed
    low      **E(K − s) ≤ c^(n(M+1)+1) Wi E(K) E(2 s')**, s' = (M+1) Σ (i p_k y_k²)², if i p_k y_k² ≤ 1/2 for all k
  Here c = 1 + 2 ε is the factor of two truncated exponentials against two (ym/TreeExp, T4), as near to 1 as wanted.  With M large s' is small on a bounded part.
  The action of the lattice enters only as the exponential of a form; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellFit
import ym.TreeExp

namespace ExpWei

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open LinkIntegral (pwR)
open BoxPiv (pick pick_t pick_f)
open PivAdd (Vc PD ev S)
open CellDbl (pvs)
open RiemGrid (c0)
open PivOne (gq)
open GauWei (ps ps_c)
open PivGau (Vn)
open PivGrid (Wi)
open ExpSwap (Bd)
open ExpGain (ex ex_nn)
open TreeExp (P S1 S2 S3 s2 Un1 Hf T4 cp cp_nn p_up p_lo p_nn s1_nn s3_nn s22_nn s3_e ex0 o1)

/-! ## a number repeated -/

def rep (t : Q) : Nat → List Q → List Q
  | 0, l => l
  | m + 1, l => t :: rep t m l

theorem rep_len (t : Q) (l : List Q) : ∀ m, (rep t m l).length = l.length + m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (rep_len t l m)

theorem rep_P (t : Q) (l : List Q) : ∀ m, P (rep t m l) = ratR.mul (P l) (pwR ratR (ratR.add ratR.one (ratR.neg t)) m)
  | 0 => by
    show P l = ratR.mul (P l) ratR.one
    generalize P l = x
    lib_ring
  | m + 1 => by
    show ratR.mul (ratR.add ratR.one (ratR.neg t)) (P (rep t m l)) = ratR.mul (P l) (ratR.mul (pwR ratR (ratR.add ratR.one (ratR.neg t)) m) (ratR.add ratR.one (ratR.neg t)))
    rw [rep_P t l m]
    generalize P l = x
    generalize pwR ratR (ratR.add ratR.one (ratR.neg t)) m = y
    lib_ring

theorem rep_1 (t : Q) (l : List Q) : ∀ m, S1 (rep t m l) = ratR.add (ratR.mul (cN ratR m) t) (S1 l)
  | 0 => by
    show S1 l = ratR.add (ratR.mul ratR.zero t) (S1 l)
    generalize S1 l = x
    lib_ring
  | m + 1 => by
    show ratR.add t (S1 (rep t m l)) = ratR.add (ratR.mul (ratR.add ratR.one (cN ratR m)) t) (S1 l)
    rw [rep_1 t l m]
    generalize S1 l = x
    generalize cN ratR m = y
    lib_ring

theorem rep_2 (t : Q) (l : List Q) : ∀ m, S2 (rep t m l) = ratR.add (ratR.mul (cN ratR m) (ratR.mul t t)) (S2 l)
  | 0 => by
    show S2 l = ratR.add (ratR.mul ratR.zero (ratR.mul t t)) (S2 l)
    generalize S2 l = x
    lib_ring
  | m + 1 => by
    show ratR.add (ratR.mul t t) (S2 (rep t m l)) = ratR.add (ratR.mul (ratR.add ratR.one (cN ratR m)) (ratR.mul t t)) (S2 l)
    rw [rep_2 t l m]
    generalize S2 l = x
    generalize cN ratR m = y
    lib_ring

theorem rep_mem (t : Q) (l : List Q) (Pr : Q → Prop) (h : Pr t) (hl : ∀ s, s ∈ l → Pr s) : ∀ m s, s ∈ rep t m l → Pr s
  | 0, s, hs => hl s hs
  | m + 1, s, hs => by
    cases hs with
    | head _ => exact h
    | tail _ g => exact rep_mem t l Pr h hl m s g

/-! ## the weight as a product over a list -/

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q)

/-- the point with its shift -/
def yk (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat (n + 1)) : Q := ratR.add (ratR.add (a n z.2) c) (ratR.mul (cN ratR z.1) h)

/-- i p y² -/
def uk (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat (n + 1)) : Q := ratR.mul i (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)))

/-- Σ p y² -/
def fo (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : (n : Nat) → Vn Nat n → Q
  | 0, _ => ratR.zero
  | n + 1, z => ratR.add (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))) (fo p a n z.2)

/-- Σ (i p y²)² -/
def f2 (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : (n : Nat) → Vn Nat n → Q
  | 0, _ => ratR.zero
  | n + 1, z => ratR.add (ratR.mul (uk i h c p a n z) (uk i h c p a n z)) (f2 p a n z.2)

/-- the list -/
def ls (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : (n : Nat) → Vn Nat n → List Q
  | 0, _ => []
  | n + 1, z => rep (uk i h c p a n z) (M + 1) (ls p a n z.2)

/-- all i p y² satisfy Pr -/
def al (Pr : Q → Prop) (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : (n : Nat) → Vn Nat n → Prop
  | 0, _ => True
  | n + 1, z => Pr (uk i h c p a n z) ∧ al Pr p a n z.2

theorem ls_len (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, (ls i M h c p a n z).length = n * (M + 1)
  | 0, _ => (Nat.zero_mul (M + 1)).symm
  | n + 1, z => by
    show (rep (uk i h c p a n z) (M + 1) (ls i M h c p a n z.2)).length = _
    rw [rep_len, ls_len p a n z.2, Nat.succ_mul]

theorem ls_1 (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, S1 (ls i M h c p a n z) = ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))
  | 0, _ => by
    show ratR.zero = ratR.mul (cN ratR (M + 1)) (ratR.mul i ratR.zero)
    generalize cN ratR (M + 1) = x
    lib_ring
  | n + 1, z => by
    show S1 (rep (uk i h c p a n z) (M + 1) (ls i M h c p a n z.2)) = ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.add (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))) (fo h c p a n z.2)))
    rw [rep_1, ls_1 p a n z.2]
    show ratR.add (ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))))) _ = _
    generalize ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)) = u
    generalize fo h c p a n z.2 = v
    generalize cN ratR (M + 1) = x
    lib_ring

theorem ls_2 (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, S2 (ls i M h c p a n z) = ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)
  | 0, _ => by
    show ratR.zero = ratR.mul (cN ratR (M + 1)) ratR.zero
    generalize cN ratR (M + 1) = x
    lib_ring
  | n + 1, z => by
    show S2 (rep (uk i h c p a n z) (M + 1) (ls i M h c p a n z.2)) = ratR.mul (cN ratR (M + 1)) (ratR.add (ratR.mul (uk i h c p a n z) (uk i h c p a n z)) (f2 i h c p a n z.2))
    rw [rep_2, ls_2 p a n z.2]
    generalize ratR.mul (uk i h c p a n z) (uk i h c p a n z) = u
    generalize f2 i h c p a n z.2 = v
    generalize cN ratR (M + 1) = x
    lib_ring

theorem ls_al (Pr : Q → Prop) (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, al i h c Pr p a n z → ∀ s, s ∈ ls i M h c p a n z → Pr s
  | 0, _, _, s, hs => nomatch hs
  | n + 1, z, H, s, hs => rep_mem _ _ Pr H.1 (ls_al Pr p a n z.2 H.2) (M + 1) s hs

include i0 in
theorem uk_nn (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat (n + 1)) : ratO.le ratR.zero (uk i h c p a n z) :=
  ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ (p0 n) (TwistGap.sq0 ratR ratO _))

include i0 in
/-- **the weight vanishes or is the product over the list** -/
theorem sup (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z,
    Wi i M h c p a n z = ratR.zero ∨ (al i h c (fun t => ratO.le ratR.zero t ∧ ratO.le t ratR.one) p a n z ∧ Wi i M h c p a n z = P (ls i M h c p a n z))
  | 0, _ => Or.inr ⟨True.intro, rfl⟩
  | n + 1, z => by
    have e : Wi i M h c p a (n + 1) z = ratR.mul (Wi i M h c p a n z.2) (pwR ratR (ps (ratR.add ratR.one (ratR.neg (uk i h c p a n z)))) (M + 1)) := rfl
    cases sup p p0 a n z.2 with
    | inl d =>
      refine Or.inl ?_
      rw [e, d]
      generalize pwR ratR (ps (ratR.add ratR.one (ratR.neg (uk i h c p a n z)))) (M + 1) = x
      lib_ring
    | inr d =>
      cases ps_c (ratR.add ratR.one (ratR.neg (uk i h c p a n z))) with
      | inl g =>
        refine Or.inr ⟨⟨⟨uk_nn i i0 h c p p0 a n z, ?_⟩, d.1⟩, ?_⟩
        · refine of_cert ratR ratO _ _ _ g.2 ?_
          rfl
        · rw [e, d.2, g.1]
          exact (rep_P (uk i h c p a n z) (ls i M h c p a n z.2) (M + 1)).symm
      | inr g =>
        refine Or.inl ?_
        rw [e, g.1]
        show ratR.mul (Wi i M h c p a n z.2) (ratR.mul (pwR ratR ratR.zero M) ratR.zero) = ratR.zero
        generalize Wi i M h c p a n z.2 = x
        generalize pwR ratR ratR.zero M = y
        lib_ring

/-- the weight is the product if all i p y² are at most 1 -/
theorem whole (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, al i h c (fun t => ratO.le t ratR.one) p a n z → Wi i M h c p a n z = P (ls i M h c p a n z)
  | 0, _, _ => rfl
  | n + 1, z, H => by
    have e : Wi i M h c p a (n + 1) z = ratR.mul (Wi i M h c p a n z.2) (pwR ratR (ps (ratR.add ratR.one (ratR.neg (uk i h c p a n z)))) (M + 1)) := rfl
    rw [e, whole p a n z.2 H.2, GauWei.ps_1 _ (to_sub ratR ratO _ _ H.1)]
    exact (rep_P (uk i h c p a n z) (ls i M h c p a n z.2) (M + 1)).symm

theorem al_mo (Pr Pr' : Q → Prop) (f : ∀ t, Pr t → Pr' t) (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q) : ∀ n z, al i h c Pr p a n z → al i h c Pr' p a n z
  | 0, _, _ => True.intro
  | n + 1, z, H => ⟨f _ H.1, al_mo Pr Pr' f p a n z.2 H.2⟩

/-! ## the exponential -/

section
variable (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat)

include i0 hB hε in
/-- **from above** -/
theorem up (T : T4 B ε N) (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat n) (K : Q) (hK : ratO.le K B)
    (hs : ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))) K) :
    ratO.le (ratR.mul (Wi i M h c p a n z) (ex N K)) (ratR.mul (cp ε (n * (M + 1) + 1)) (ex N (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))))))) := by
  have d0 := ex_nn N _ (to_sub ratR ratO _ _ hs)
  have c1 := cp_nn ε hε
  cases sup i i0 M h c p p0 a n z with
  | inl e =>
    rw [e]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ (c1 _) d0)
    generalize ex N K = x
    lib_ring
  | inr e =>
    have hu : Un1 (ls i M h c p a n z) := ls_al i M h c _ p a n z e.1
    have n1 := s1_nn _ hu
    have pn := p_nn _ hu
    have ln := ls_len i M h c p a n z
    rw [e.2]
    rw [← ls_1] at hs d0 ⊢
    generalize ls i M h c p a n z = l at hu n1 pn ln hs d0 ⊢
    have r := p_up B ε hB hε N T l hu (ratO.le_trans _ _ _ hs hK)
    have q := T K ratR.zero (ratR.add K (ratR.neg (S1 l))) (S1 l) ⟨ratO.le_trans _ _ _ n1 hs, hK⟩ ⟨ratO.le_refl _, hB⟩
      ⟨to_sub ratR ratO _ _ hs, ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n1 (by
        generalize S1 l = u
        lib_ring)) hK⟩ ⟨n1, ratO.le_trans _ _ _ hs hK⟩ (R2aAbs.leq ratR ratO _ _ (by
        generalize S1 l = u
        lib_ring))
    rw [ex0] at q
    rw [ln] at r
    have k1 := ratO.mul_nonneg _ _ pn (to_sub ratR ratO _ _ q)
    have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TreeExp.c0 ε hε) d0) (to_sub ratR ratO _ _ r)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k1 k2) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε (n * (M + 1)))) _) _ = _
    generalize ex N (ratR.add K (ratR.neg (S1 l))) = x1
    generalize ex N (S1 l) = x2
    generalize ex N K = x3
    generalize cp ε (n * (M + 1)) = x4
    generalize P l = x5
    lib_ring

include i0 hB hε in
/-- **from below** -/
theorem low (T : T4 B ε (N + 1)) (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) (n : Nat) (z : Vn Nat n) (K : Q)
    (hf : al i h c (fun t => ratO.le (ratR.add t t) ratR.one) p a n z)
    (hs : ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))) K)
    (hb : ratO.le (ratR.add K (ratR.add (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)))) B) :
    ratO.le (ex (N + 1) (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))))))
      (ratR.mul (cp ε (n * (M + 1) + 1)) (ratR.mul (ratR.mul (Wi i M h c p a n z) (ex (N + 1) K)) (ex (N + 1) (ratR.add (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)))))) := by
  have an : ∀ n (z : Vn Nat n), al i h c (fun t => ratO.le (ratR.add t t) ratR.one) p a n z → al i h c (fun t => ratO.le ratR.zero t ∧ ratO.le (ratR.add t t) ratR.one) p a n z := by
    intro n
    induction n with
    | zero => exact fun _ _ => True.intro
    | succ n ih => exact fun z H => ⟨⟨uk_nn i i0 h c p p0 a n z, H.1⟩, ih z.2 H.2⟩
  have hh : Hf (ls i M h c p a n z) := ls_al i M h c _ p a n z (an n z hf)
  have w := whole i M h c p a n z (al_mo i h c _ _ (fun t ht => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ht.2) ht.1) (by lib_ring)) p a n z (an n z hf))
  have hu : Un1 (ls i M h c p a n z) := fun s g => ⟨(hh s g).1, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (hh s g).2) (hh s g).1) (by lib_ring)⟩
  have ln := ls_len i M h c p a n z
  rw [w]
  rw [← ls_1] at hs ⊢
  rw [← ls_2] at hb ⊢
  generalize ls i M h c p a n z = l at hh hu ln hs hb ⊢
  have n1 := s1_nn l hu
  have n2 := s22_nn l
  have n3 := s3_nn l hh
  have n4 := nn_add ratR ratO _ _ n2 n2
  have pn := p_nn l hu
  have K0 := ratO.le_trans _ _ _ n1 hs
  have e3 := s3_e l
  have b4 : ratO.le (ratR.add (S2 l) (S2 l)) B := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ K0 (by
    generalize S2 l = u
    lib_ring)) hb
  have bK : ratO.le K B := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n4 (by
    generalize S2 l = u
    lib_ring)) hb
  have b3 : ratO.le (S3 l) B := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hs) ?_) hb
    rw [e3]
    generalize S2 l = u
    generalize S1 l = v
    lib_ring
  have r := p_lo B ε hB hε N T l hh b3
  have q := T (ratR.add K (ratR.neg (S1 l))) (S3 l) K (ratR.add (S2 l) (S2 l)) ⟨to_sub ratR ratO _ _ hs, ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n1 (by
      generalize S1 l = u
      lib_ring)) bK⟩ ⟨n3, b3⟩ ⟨K0, bK⟩ ⟨n4, b4⟩ (R2aAbs.leq ratR ratO _ _ (by
      rw [e3]
      generalize S2 l = u
      generalize S1 l = v
      lib_ring))
  have d0 := ex_nn (N + 1) _ (to_sub ratR ratO _ _ hs)
  rw [ln] at r
  have cn := cp_nn ε hε (n * (M + 1))
  have k1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn pn) (to_sub ratR ratO _ _ q)
  have k2 := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ r)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k1 k2) ?_
  show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε (n * (M + 1)))) _) _ = _
  generalize ex (N + 1) (ratR.add K (ratR.neg (S1 l))) = x1
  generalize ex (N + 1) (S3 l) = x2
  generalize ex (N + 1) K = x3
  generalize ex (N + 1) (ratR.add (S2 l) (S2 l)) = x6
  generalize cp ε (n * (M + 1)) = x4
  generalize P l = x5
  lib_ring
end

/-! ## the form of the pivot data -/

/-- the point of the grid -/
def xv : (n : Nat) → Vn Nat n → Vc n
  | 0, _ => ()
  | n + 1, z => (ratR.add c (ratR.mul (cN ratR z.1) h), xv n z.2)

def av1 (n k : Nat) (A : Vc n) (r : Vn Nat k) (q : Q) : Decidable (k = n) → Q
  | isTrue e => ev n A (xv h c n (e ▸ r))
  | isFalse _ => q

/-- the shifts of the pivot data -/
def av : (n : Nat) → PD n → (k : Nat) → Vn Nat k → Q
  | 0, _, _, _ => ratR.zero
  | n + 1, D, k, r => av1 h c n k D.1.2 r (av n D.2 k r) (Nat.decEq k n)

theorem av_t (n : Nat) (D : PD (n + 1)) (r : Vn Nat n) : av h c (n + 1) D n r = ev n D.1.2 (xv h c n r) := by
  show av1 h c n n D.1.2 r (av h c n D.2 n r) (Nat.decEq n n) = _
  cases Nat.decEq n n with
  | isTrue _ => rfl
  | isFalse k => exact absurd rfl k

theorem av_f (n : Nat) (D : PD (n + 1)) (k : Nat) (hk : k < n) (r : Vn Nat k) : av h c (n + 1) D k r = av h c n D.2 k r := by
  show av1 h c n k D.1.2 r (av h c n D.2 k r) (Nat.decEq k n) = _
  cases Nat.decEq k n with
  | isTrue e => exact absurd (e ▸ hk) (Nat.lt_irrefl _)
  | isFalse _ => rfl

theorem fo_cg (p p' : Nat → Q) (a a' : (n : Nat) → Vn Nat n → Q) : ∀ n, (∀ k, k < n → p k = p' k) → (∀ k, k < n → ∀ r, a k r = a' k r) → ∀ z, fo h c p a n z = fo h c p' a' n z
  | 0, _, _, _ => rfl
  | n + 1, H, H', z => by
    show ratR.add (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))) (fo h c p a n z.2) = ratR.add (ratR.mul (p' n) (ratR.mul (yk h c a' n z) (yk h c a' n z))) (fo h c p' a' n z.2)
    rw [fo_cg p p' a a' n (fun k hk => H k (Nat.lt_succ_of_lt hk)) (fun k hk => H' k (Nat.lt_succ_of_lt hk)) z.2, H n (Nat.lt_succ_self n)]
    unfold yk
    rw [H' n (Nat.lt_succ_self n)]

/-- **the form at the point of the grid** -/
theorem fo_S : ∀ (n : Nat) (D : PD n) (z : Vn Nat n), fo h c (pvs n D) (av h c n D) n z = S n D (xv h c n z)
  | 0, _, _ => rfl
  | n + 1, D, z => by
    have e := fo_cg h c (pvs (n + 1) D) (pvs n D.2) (av h c (n + 1) D) (av h c n D.2) n (fun k hk => pick_f _ _ (fun g : k = n => absurd hk (g ▸ Nat.lt_irrefl k)) _) (fun k hk r => av_f h c n D k hk r) z.2
    have e1 : pvs (n + 1) D n = D.1.1 := pick_t _ _ rfl _
    show ratR.add (ratR.mul (pvs (n + 1) D n) (ratR.mul (yk h c (av h c (n + 1) D) n z) (yk h c (av h c (n + 1) D) n z))) (fo h c (pvs (n + 1) D) (av h c (n + 1) D) n z.2)
      = ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add c (ratR.mul (cN ratR z.1) h)) (ev n D.1.2 (xv h c n z.2))) (ratR.add (ratR.add c (ratR.mul (cN ratR z.1) h)) (ev n D.1.2 (xv h c n z.2))))) (S n D.2 (xv h c n z.2))
    rw [e, fo_S n D.2 z.2, e1]
    unfold yk
    rw [av_t]
    generalize ev n D.1.2 (xv h c n z.2) = u
    generalize S n D.2 (xv h c n z.2) = v
    generalize ratR.mul (cN ratR z.1) h = w
    lib_ring
end

end ExpWei
#print axioms ExpWei.rep_len
#print axioms ExpWei.rep_P
#print axioms ExpWei.rep_1
#print axioms ExpWei.rep_2
#print axioms ExpWei.rep_mem
#print axioms ExpWei.ls_len
#print axioms ExpWei.ls_1
#print axioms ExpWei.ls_2
#print axioms ExpWei.ls_al
#print axioms ExpWei.uk_nn
#print axioms ExpWei.sup
#print axioms ExpWei.whole
#print axioms ExpWei.al_mo
#print axioms ExpWei.up
#print axioms ExpWei.low
#print axioms ExpWei.av_t
#print axioms ExpWei.av_f
#print axioms ExpWei.fo_cg
#print axioms ExpWei.fo_S
