/-
  ym/TreeExp — T45, CL1-b3 (Band0, region of BandP, step 47m-12j): the polynomial weight of the links of a tree against the exponential weight.
  The kernel of the box must be a polynomial, so the tree links have the weight ((1 + re)/2)^k = (1 - t)^k, t = (1 - re)/2 in [0, 1].
  The step inequality of ym/ExchNum has the weight e^(-B), B = the sum of k t (1 - t), instead.
    geo      (1 - t) E_N(t) ≤ 1
    inc      1 ≤ (1 - t) E_N(t + 2 t²) for t ≤ 1/2
    T4       two truncated exponentials against two at the order N, up to the factor c = 1 + 2 ε
    up       **P E(K₀) E(w) ≤ c^(k + 2) E(z - B)** for K₀ + w = z, P the product of k factors 1 - t: no smallness is needed
    low      **E(z - B) ≤ c^(k + 2) P E(K₀) E(w) E(3 Σ t²)** for t ≤ 1/2
  E = E_N is the truncated exponential.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OneWay
import ym.ExchEnd

namespace TreeExp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open ExpSwap (Bd)
open ExpGain (ex ex_nn tk tk_nn)
open SU2Char (cN)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO

/-- the coefficients are at most 1 -/
theorem cf1 : ∀ k, ratO.le (ExpRat.cfQ k) ratR.one
  | 0 => ratO.le_refl _
  | k + 1 => by
    have e := ExpGain.cf_succ k
    have n := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO o1 k) (ExpRat.cfQ_nn (k + 1))
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n ?_) (cf1 k)
    rw [← e]
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR k)) _) _ = _
    generalize cN ratR k = x
    generalize ExpRat.cfQ (k + 1) = y
    lib_ring

theorem pnn (t : Q) (t0 : ratO.le ratR.zero t) : ∀ k, ratO.le ratR.zero (LinkIntegral.pwR ratR t k)
  | 0 => o1
  | k + 1 => ratO.mul_nonneg _ _ (pnn t t0 k) t0

theorem tk1 (t : Q) (t0 : ratO.le ratR.zero t) (k : Nat) : ratO.le (tk t k) (LinkIntegral.pwR ratR t k) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cf1 k)) (pnn t t0 k)) ?_
  unfold ExpGain.tk
  lib_ring

/-- the geometric series, with its remainder -/
theorem geo' (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le t ratR.one) : ∀ N, ratO.le (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ex N t)) (LinkIntegral.pwR ratR t (N + 1))) ratR.one
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))) (ratR.mul ratR.one t) = _
    lib_ring)
  | N + 1 => by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) (to_sub ratR ratO _ _ (tk1 t t0 (N + 1)))) ?_) (geo' t t0 t1 N)
    show ratR.add _ (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ratR.add (ex N t) (tk t (N + 1)))) (ratR.mul (LinkIntegral.pwR ratR t (N + 1)) t))) = _
    generalize LinkIntegral.pwR ratR t (N + 1) = p
    generalize tk t (N + 1) = q
    generalize ex N t = e
    lib_ring

/-- **(1 - t) E(t) ≤ 1** -/
theorem geo (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le t ratR.one) (N : Nat) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ex N t)) ratR.one := by
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (pnn t t0 (N + 1)) ?_) (geo' t t0 t1 N)
  generalize LinkIntegral.pwR ratR t (N + 1) = p
  generalize ex N t = e
  lib_ring

/-- 1 + x ≤ E(x) from the order 1 on -/
theorem lin (x : Q) (x0 : ratO.le ratR.zero x) : ∀ N, ratO.le (ratR.add ratR.one x) (ex (N + 1) x)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    have c1 : ExpRat.cfQ 1 = ratR.one := by
      have a := ExpGain.cf_succ 0
      rw [show cN ratR (0 + 1) = ratR.add ratR.one ratR.zero from rfl, show ExpRat.cfQ 0 = ratR.one from rfl] at a
      refine Eq.trans ?_ a
      show ExpRat.cfQ (0 + 1) = ratR.mul (ratR.add ratR.one ratR.zero) (ExpRat.cfQ (0 + 1))
      generalize ExpRat.cfQ (0 + 1) = x
      lib_ring
    show _ = ratR.add (ratR.add ratR.zero (ratR.mul ratR.one ratR.one)) (ratR.mul (ExpRat.cfQ 1) (ratR.mul ratR.one x))
    rw [c1]
    lib_ring)
  | N + 1 => by
    refine ratO.le_trans _ _ _ (lin x x0 N) (of_cert ratR ratO _ _ _ (tk_nn x x0 (N + 2)) ?_)
    show ratR.add (ratR.add (ex (N + 1) x) (tk x (N + 2))) (ratR.neg (ex (N + 1) x)) = _
    generalize ex (N + 1) x = e
    lib_ring

/-- t + 2 t² -/
def s2 (t : Q) : Q := ratR.add t (ratR.add (ratR.mul t t) (ratR.mul t t))
theorem s2_nn (t : Q) (t0 : ratO.le ratR.zero t) : ratO.le ratR.zero (s2 t) :=
  nn_add ratR ratO _ _ t0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ t0 t0) (ratO.mul_nonneg _ _ t0 t0))

/-- **1 ≤ (1 - t) E(t + 2 t²)** -/
theorem inc (t : Q) (t0 : ratO.le ratR.zero t) (t2 : ratO.le (ratR.add t t) ratR.one) (N : Nat) : ratO.le ratR.one (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ex (N + 1) (s2 t))) := by
  have t1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg t)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t2) t0) (by lib_ring)
  have l := ratO.mul_nonneg _ _ t1 (to_sub ratR ratO _ _ (lin (s2 t) (s2_nn t t0) N))
  have m := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) (to_sub ratR ratO _ _ t2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ l m) ?_
  generalize ex (N + 1) (s2 t) = e
  unfold s2
  lib_ring

/-- **two truncated exponentials against two at the order N** -/
def T4 (M ε : Q) (N : Nat) : Prop := ∀ a1 a2 b1 b2, Bd M a1 → Bd M a2 → Bd M b1 → Bd M b2 → ratO.le (ratR.add a1 a2) (ratR.add b1 b2) →
  ratO.le (ratR.mul (ex N a1) (ex N a2)) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ex N b1) (ex N b2)))

theorem ex0 (N : Nat) : ex N ratR.zero = ratR.one := by
  refine ratO.le_antisymm _ _ ?_ (ActLim.ex_one_le _ (ratO.le_refl _) N)
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (geo ratR.zero (ratO.le_refl _) o1 N)
  lib_ring

/-- T4 holds from some order on -/
theorem t4 (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) : ∃ N0, ∀ j, T4 M ε (N0 + j) := by
  obtain ⟨N0, h⟩ := ExpSwap.three M ε hM hε hε0
  refine ⟨N0, fun j a1 a2 b1 b2 h1 h2 h3 h4 l => ?_⟩
  have z : Bd M ratR.zero := ⟨ratO.le_refl _, hM⟩
  have q := h j a1 a2 ratR.zero ratR.zero b1 b2 ratR.zero h1 h2 z z h3 h4 z (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ l) (by lib_ring))
  rw [ex0] at q
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ q) ?_
  generalize ex (N0 + j) a1 = x1
  generalize ex (N0 + j) a2 = x2
  generalize ex (N0 + j) b1 = x3
  generalize ex (N0 + j) b2 = x4
  lib_ring

/-! ## lists of numbers t -/

def P : List Q → Q
  | [] => ratR.one
  | t :: l => ratR.mul (ratR.add ratR.one (ratR.neg t)) (P l)
/-- the sum of the numbers -/
def S1 : List Q → Q
  | [] => ratR.zero
  | t :: l => ratR.add t (S1 l)
/-- the sum of the squares -/
def S2 : List Q → Q
  | [] => ratR.zero
  | t :: l => ratR.add (ratR.mul t t) (S2 l)
/-- the sum of t + 2 t² -/
def S3 : List Q → Q
  | [] => ratR.zero
  | t :: l => ratR.add (s2 t) (S3 l)

/-- the numbers lie in [0, 1] -/
def Un1 (l : List Q) : Prop := ∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le t ratR.one
/-- the numbers lie in [0, 1/2] -/
def Hf (l : List Q) : Prop := ∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le (ratR.add t t) ratR.one

theorem s3_e : ∀ l, S3 l = ratR.add (S1 l) (ratR.add (S2 l) (S2 l))
  | [] => by
    show ratR.zero = ratR.add ratR.zero (ratR.add ratR.zero ratR.zero)
    lib_ring
  | t :: l => by
    show ratR.add (s2 t) (S3 l) = ratR.add (ratR.add t (S1 l)) (ratR.add (ratR.add (ratR.mul t t) (S2 l)) (ratR.add (ratR.mul t t) (S2 l)))
    rw [s3_e l]
    unfold s2
    lib_ring

theorem s1_nn : ∀ l, Un1 l → ratO.le ratR.zero (S1 l)
  | [], _ => ratO.le_refl _
  | t :: l, h => nn_add ratR ratO _ _ (h t (List.Mem.head _)).1 (s1_nn l (fun s g => h s (List.Mem.tail _ g)))
theorem s3_nn : ∀ l, Hf l → ratO.le ratR.zero (S3 l)
  | [], _ => ratO.le_refl _
  | t :: l, h => nn_add ratR ratO _ _ (s2_nn t (h t (List.Mem.head _)).1) (s3_nn l (fun s g => h s (List.Mem.tail _ g)))
theorem s22_nn : ∀ l : List Q, ratO.le ratR.zero (S2 l)
  | [] => ratO.le_refl _
  | t :: l => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t) (s22_nn l)
theorem p_nn : ∀ l, Un1 l → ratO.le ratR.zero (P l)
  | [], _ => o1
  | t :: l, h => ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (h t (List.Mem.head _)).2) (p_nn l (fun s g => h s (List.Mem.tail _ g)))

/-- the powers of the factor of one comparison -/
def cp (ε : Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε n)

section
variable (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (N : Nat) (T : T4 M ε N)

include hε in
theorem c0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ε ε)) := nn_add ratR ratO _ _ o1 (nn_add ratR ratO _ _ hε hε)

include hε in
theorem cp_nn : ∀ n, ratO.le ratR.zero (cp ε n)
  | 0 => o1
  | n + 1 => ratO.mul_nonneg _ _ (c0 ε hε) (cp_nn n)

include hM hε T in
/-- **the product against the exponential of the sum** -/
theorem p_up : ∀ l, Un1 l → ratO.le (S1 l) M → ratO.le (ratR.mul (P l) (ex N (S1 l))) (cp ε l.length)
  | [], _, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul ratR.one (ex N ratR.zero) = ratR.one
    rw [ex0]
    lib_ring)
  | t :: l, h, hS => by
    have ht := h t (List.Mem.head _)
    have hl : Un1 l := fun s g => h s (List.Mem.tail _ g)
    have n1 := s1_nn l hl
    have b1 : ratO.le t M := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n1 (by
      show ratR.add (ratR.add t (S1 l)) (ratR.neg t) = _
      lib_ring)) hS
    have b2 : ratO.le (S1 l) M := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ ht.1 (by
      show ratR.add (ratR.add t (S1 l)) (ratR.neg (S1 l)) = _
      lib_ring)) hS
    have q := T (S1 (t :: l)) ratR.zero t (S1 l) ⟨nn_add ratR ratO _ _ ht.1 n1, hS⟩ ⟨ratO.le_refl _, hM⟩ ⟨ht.1, b1⟩ ⟨n1, b2⟩ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (ratR.add t (S1 l)) ratR.zero = _
      lib_ring))
    rw [ex0] at q
    have g := geo t ht.1 ht.2 N
    have r := p_up l hl b2
    have pl := p_nn l hl
    have tn := to_sub ratR ratO _ _ ht.2
    have cn := c0 ε hε
    have x0 := ratO.mul_nonneg _ _ pl (ex_nn N _ n1)
    show ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg t)) (P l)) (ex N (S1 (t :: l)))) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε l.length))
    have k1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ tn pl) (to_sub ratR ratO _ _ q)
    have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn x0) (to_sub ratR ratO _ _ g)
    have k3 := ratO.mul_nonneg _ _ cn (to_sub ratR ratO _ _ r)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) k3) ?_
    generalize ex N (S1 (t :: l)) = x1
    generalize ex N (S1 l) = x2
    generalize ex N t = x3
    generalize cp ε l.length = x4
    generalize P l = x5
    lib_ring

include hM hε in
theorem p_lo (T : T4 M ε (N + 1)) : ∀ l, Hf l → ratO.le (S3 l) M → ratO.le ratR.one (ratR.mul (cp ε l.length) (ratR.mul (P l) (ex (N + 1) (S3 l))))
  | [], _, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.mul ratR.one (ratR.mul ratR.one (ex (N + 1) ratR.zero))
    rw [ex0]
    lib_ring)
  | t :: l, h, hS => by
    have ht := h t (List.Mem.head _)
    have hl : Hf l := fun s g => h s (List.Mem.tail _ g)
    have n1 := s3_nn l hl
    have n2 := s2_nn t ht.1
    have b1 : ratO.le (s2 t) M := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n1 (by
      show ratR.add (ratR.add (s2 t) (S3 l)) (ratR.neg (s2 t)) = _
      generalize s2 t = a
      lib_ring)) hS
    have b2 : ratO.le (S3 l) M := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ n2 (by
      show ratR.add (ratR.add (s2 t) (S3 l)) (ratR.neg (S3 l)) = _
      generalize s2 t = a
      lib_ring)) hS
    have q := T (s2 t) (S3 l) (S3 (t :: l)) ratR.zero ⟨n2, b1⟩ ⟨n1, b2⟩ ⟨nn_add ratR ratO _ _ n2 n1, hS⟩ ⟨ratO.le_refl _, hM⟩ (R2aAbs.leq ratR ratO _ _ (by
      show _ = ratR.add (ratR.add (s2 t) (S3 l)) ratR.zero
      generalize s2 t = a
      lib_ring))
    rw [ex0] at q
    have g := inc t ht.1 ht.2 N
    have r := p_lo T l hl b2
    have t1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg t)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ht.2) ht.1) (by lib_ring)
    have pl := p_nn l (fun s g => ⟨(hl s g).1, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (hl s g).2) (hl s g).1) (by lib_ring)⟩)
    have cl := cp_nn ε hε l.length
    have y0 := ratO.le_trans _ _ _ o1 g
    show ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε l.length)) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg t)) (P l)) (ex (N + 1) (S3 (t :: l)))))
    have k1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cl (ratO.mul_nonneg _ _ t1 pl)) (to_sub ratR ratO _ _ q)
    have k2 := ratO.mul_nonneg _ _ y0 (to_sub ratR ratO _ _ r)
    have k3 := to_sub ratR ratO _ _ g
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) k3) ?_
    generalize ex (N + 1) (S3 (t :: l)) = x1
    generalize ex (N + 1) (S3 l) = x2
    generalize ex (N + 1) (s2 t) = x3
    generalize cp ε l.length = x4
    generalize P l = x5
    lib_ring

/-- the exponent of the tree: the sum of t (1 - t) -/
def Bt (l : List Q) : Q := ratR.add (S1 l) (ratR.neg (S2 l))

include hM hε T in
/-- **the polynomial weight is at most the exponential weight** -/
theorem up (l : List Q) (h : Un1 l) (hS : ratO.le (S1 l) M) (K0 w z : Q) (hK : Bd M K0) (hw : Bd M w) (e : ratR.add K0 w = z) (hz : Bd M (ratR.add z (ratR.neg (Bt l)))) :
    ratO.le (ratR.mul (P l) (ratR.mul (ex N K0) (ex N w))) (ratR.mul (cp ε (l.length + 1)) (ex N (ratR.add z (ratR.neg (Bt l))))) := by
  have n1 := s1_nn l h
  have q := T K0 w (ratR.add z (ratR.neg (Bt l))) (S1 l) hK hw hz ⟨n1, hS⟩ (by
    refine of_cert ratR ratO _ _ _ (s22_nn l) ?_
    rw [← e]
    unfold Bt
    lib_ring)
  have r := p_up M ε hM hε N T l h hS
  have pl := p_nn l h
  have cn := c0 ε hε
  have k1 := ratO.mul_nonneg _ _ pl (to_sub ratR ratO _ _ q)
  have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn (ex_nn N _ hz.1)) (to_sub ratR ratO _ _ r)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k1 k2) ?_
  show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε l.length)) _) _ = _
  generalize ex N (ratR.add z (ratR.neg (Bt l))) = x1
  generalize ex N (S1 l) = x2
  generalize ex N K0 = x3
  generalize ex N w = x4
  generalize cp ε l.length = x5
  generalize P l = x6
  lib_ring

/-- three times the sum of the squares -/
def S6 (l : List Q) : Q := ratR.add (S2 l) (ratR.add (S2 l) (S2 l))

include hM hε in
/-- **the exponential weight is at most the polynomial weight, up to E(3 Σ t²)** -/
theorem low (T : T4 M ε (N + 1)) (l : List Q) (h : Hf l) (hS : ratO.le (S3 l) M) (h6 : ratO.le (S6 l) M) (K0 w z : Q) (hK : Bd M K0) (hw : Bd M w) (e : ratR.add K0 w = z) (hz1 : ratO.le z M) (hz : Bd M (ratR.add z (ratR.neg (Bt l)))) :
    ratO.le (ex (N + 1) (ratR.add z (ratR.neg (Bt l)))) (ratR.mul (cp ε (l.length + 2)) (ratR.mul (ratR.mul (P l) (ratR.mul (ex (N + 1) K0) (ex (N + 1) w))) (ex (N + 1) (S6 l)))) := by
  have n3 := s3_nn l h
  have n2 := s22_nn l
  have n6 : ratO.le ratR.zero (S6 l) := nn_add ratR ratO _ _ n2 (nn_add ratR ratO _ _ n2 n2)
  have nz : ratO.le ratR.zero z := by
    rw [← e]
    exact nn_add ratR ratO _ _ hK.1 hw.1
  have q := T (ratR.add z (ratR.neg (Bt l))) (S3 l) z (S6 l) hz ⟨n3, hS⟩ ⟨nz, hz1⟩ ⟨n6, h6⟩ (R2aAbs.leq ratR ratO _ _ (by
    rw [s3_e]
    unfold Bt S6
    lib_ring))
  have q2 := T z ratR.zero K0 w ⟨nz, hz1⟩ ⟨ratO.le_refl _, hM⟩ hK hw (R2aAbs.leq ratR ratO _ _ (by
    rw [← e]
    lib_ring))
  rw [ex0] at q2
  have r := p_lo M ε hM hε N T l h hS
  have pl := p_nn l (fun s g => ⟨(h s g).1, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h s g).2) (h s g).1) (by lib_ring)⟩)
  have cn := c0 ε hε
  have cl := cp_nn ε hε l.length
  have k1 := ratO.mul_nonneg _ _ (ex_nn (N + 1) _ hz.1) (to_sub ratR ratO _ _ r)
  have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cl pl) (to_sub ratR ratO _ _ q)
  have k3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn (ratO.mul_nonneg _ _ cl pl)) (ratO.mul_nonneg _ _ (ex_nn (N + 1) _ n6) (to_sub ratR ratO _ _ q2))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) k3) ?_
  show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε l.length))) _) _ = _
  generalize ex (N + 1) (ratR.add z (ratR.neg (Bt l))) = x1
  generalize ex (N + 1) (S3 l) = x2
  generalize ex (N + 1) (S6 l) = x3
  generalize ex (N + 1) K0 = x4
  generalize ex (N + 1) w = x5
  generalize ex (N + 1) z = x7
  generalize cp ε l.length = x8
  generalize P l = x6
  lib_ring
end

end TreeExp
#print axioms TreeExp.o1
#print axioms TreeExp.cf1
#print axioms TreeExp.pnn
#print axioms TreeExp.tk1
#print axioms TreeExp.geo'
#print axioms TreeExp.geo
#print axioms TreeExp.lin
#print axioms TreeExp.s2_nn
#print axioms TreeExp.inc
#print axioms TreeExp.ex0
#print axioms TreeExp.t4
#print axioms TreeExp.s3_e
#print axioms TreeExp.s1_nn
#print axioms TreeExp.s3_nn
#print axioms TreeExp.s22_nn
#print axioms TreeExp.p_nn
#print axioms TreeExp.c0
#print axioms TreeExp.cp_nn
#print axioms TreeExp.p_up
#print axioms TreeExp.p_lo
#print axioms TreeExp.up
#print axioms TreeExp.low
