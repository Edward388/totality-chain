/-
  ym/RadMom — T45, CL1-b2, step 1 of "a polynomial that is ≥ 0 at every rational point of SU(2) has integral ≥ 0".
  The moments of the sum of n signs ±1, with the size of the error, over every ordered commutative ring; no division, no probability.
    Sm n g x     the sum of g(x ± 1 ± … ± 1) over the 2^n choices of n signs
    stein        Sm (n+1) ((y − x) g) x = (n+1) (Sm n g (x+1) − Sm n g (x−1))
    odd0         the odd moments vanish
    lead         **N |Sm n y^{2j} − (2j−1)!! 2^n N^j| ≤ C_j 2^n N^j**, N = n + 1, for all n, with C_j independent of n
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.SU2CharExp
import ym.B2Box
import lib.NatSub

namespace RadMom

open YMChain QBinom UVRec
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R)

/-- powers -/
def p (y : R) : Nat → R
  | 0 => K.one
  | i + 1 => K.mul (p y i) y

/-- the sum over n signs -/
def Sm : Nat → (R → R) → R → R
  | 0, g, x => g x
  | n + 1, g, x => K.add (Sm n g (K.add x K.one)) (Sm n g (K.add x (K.neg K.one)))

theorem Sm_ext (f g : R → R) (h : ∀ y, f y = g y) : ∀ n x, Sm K n f x = Sm K n g x
  | 0, x => h x
  | n + 1, x => by
    show K.add _ _ = K.add _ _
    rw [Sm_ext f g h n, Sm_ext f g h n]

theorem Sm_add (f g : R → R) : ∀ n x, Sm K n (fun y => K.add (f y) (g y)) x = K.add (Sm K n f x) (Sm K n g x)
  | 0, _ => rfl
  | n + 1, x => by
    show K.add (Sm K n _ _) (Sm K n _ _) = K.add (K.add (Sm K n f _) (Sm K n f _)) (K.add (Sm K n g _) (Sm K n g _))
    rw [Sm_add f g n, Sm_add f g n]
    lib_ring

theorem Sm_smul (c : R) (f : R → R) : ∀ n x, Sm K n (fun y => K.mul c (f y)) x = K.mul c (Sm K n f x)
  | 0, _ => rfl
  | n + 1, x => by
    show K.add (Sm K n _ _) (Sm K n _ _) = K.mul c (K.add (Sm K n f _) (Sm K n f _))
    rw [Sm_smul c f n, Sm_smul c f n]
    lib_ring

/-- translation -/
theorem Sm_tr (f : R → R) (a : R) : ∀ n x, Sm K n f (K.add x a) = Sm K n (fun y => f (K.add y a)) x
  | 0, _ => rfl
  | n + 1, x => by
    show K.add (Sm K n f _) (Sm K n f _) = K.add (Sm K n _ _) (Sm K n _ _)
    rw [← Sm_tr f a n, ← Sm_tr f a n, show K.add (K.add x a) K.one = K.add (K.add x K.one) a from by lib_ring,
      show K.add (K.add x a) (K.neg K.one) = K.add (K.add x (K.neg K.one)) a from by lib_ring]

/-- reflection -/
theorem Sm_neg (f : R → R) : ∀ n x, Sm K n (fun y => f (K.neg y)) x = Sm K n f (K.neg x)
  | 0, _ => rfl
  | n + 1, x => by
    show K.add (Sm K n _ _) (Sm K n _ _) = K.add (Sm K n f _) (Sm K n f _)
    rw [Sm_neg f n, Sm_neg f n, show K.neg (K.add x K.one) = K.add (K.neg x) (K.neg K.one) from by lib_ring,
      show K.neg (K.add x (K.neg K.one)) = K.add (K.neg x) K.one from by lib_ring]
    exact K.add_comm _ _

/-- **summation by parts** -/
theorem stein (g : R → R) : ∀ n x, Sm K (n + 1) (fun y => K.mul (K.add y (K.neg x)) (g y)) x =
    K.mul (cN K (n + 1)) (K.add (Sm K n g (K.add x K.one)) (K.neg (Sm K n g (K.add x (K.neg K.one)))))
  | 0, x => by
    show K.add (K.mul (K.add (K.add x K.one) (K.neg x)) (g (K.add x K.one))) (K.mul (K.add (K.add x (K.neg K.one)) (K.neg x)) (g (K.add x (K.neg K.one)))) =
      K.mul (K.add K.one K.zero) (K.add (g (K.add x K.one)) (K.neg (g (K.add x (K.neg K.one)))))
    generalize g (K.add x K.one) = a
    generalize g (K.add x (K.neg K.one)) = b
    lib_ring
  | n + 1, x => by
    have sp : ∀ a z, Sm K (n + 1) (fun y => K.mul (K.add y (K.neg x)) (g y)) z =
        K.add (Sm K (n + 1) (fun y => K.mul (K.add y (K.neg (K.add x a))) (g y)) z) (K.mul a (Sm K (n + 1) g z)) := fun a z => by
      rw [← Sm_smul, ← Sm_add]
      exact Sm_ext K _ _ (fun y => by lib_ring) _ _
    show K.add (Sm K (n + 1) _ (K.add x K.one)) (Sm K (n + 1) _ (K.add x (K.neg K.one))) = K.mul (K.add K.one (cN K (n + 1))) _
    rw [sp K.one (K.add x K.one), sp (K.neg K.one) (K.add x (K.neg K.one)), stein g n (K.add x K.one), stein g n (K.add x (K.neg K.one))]
    show _ = K.mul _ (K.add (K.add (Sm K n g (K.add (K.add x K.one) K.one)) (Sm K n g (K.add (K.add x K.one) (K.neg K.one))))
      (K.neg (K.add (Sm K n g (K.add (K.add x (K.neg K.one)) K.one)) (Sm K n g (K.add (K.add x (K.neg K.one)) (K.neg K.one))))))
    show K.add (K.add _ (K.mul K.one (K.add (Sm K n g (K.add (K.add x K.one) K.one)) (Sm K n g (K.add (K.add x K.one) (K.neg K.one))))))
      (K.add _ (K.mul (K.neg K.one) (K.add (Sm K n g (K.add (K.add x (K.neg K.one)) K.one)) (Sm K n g (K.add (K.add x (K.neg K.one)) (K.neg K.one)))))) = _
    rw [show K.add (K.add x (K.neg K.one)) K.one = K.add (K.add x K.one) (K.neg K.one) from by lib_ring]
    generalize Sm K n g (K.add (K.add x K.one) K.one) = a
    generalize Sm K n g (K.add (K.add x K.one) (K.neg K.one)) = b
    generalize Sm K n g (K.add (K.add x (K.neg K.one)) (K.neg K.one)) = c
    generalize cN K (n + 1) = N
    lib_ring

/-- the moments -/
def mu (k n : Nat) : R := Sm K n (fun y => p K y k) K.zero

theorem dbl_zero (O : ORing K) (x : R) (h : K.add x x = K.zero) : x = K.zero := by
  cases O.le_total K.zero x with
  | inl a =>
    refine O.le_antisymm _ _ (of_cert K O _ _ _ a ?_) a
    refine Eq.trans (b := K.add x (K.neg (K.add x x))) (by lib_ring) ?_
    rw [h]
    lib_ring
  | inr a =>
    refine O.le_antisymm _ _ a (of_cert K O _ _ _ (to_sub K O _ _ a) ?_)
    refine Eq.trans (b := K.add (K.add x x) (K.neg x)) (by lib_ring) ?_
    rw [h]

/-- twice a number -/
def dd : Nat → Nat
  | 0 => 0
  | j + 1 => dd j + 2

theorem p_neg (y : R) : ∀ j, p K (K.neg y) (dd j) = p K y (dd j)
  | 0 => rfl
  | j + 1 => by
    show K.mul (K.mul (p K (K.neg y) (dd j)) (K.neg y)) (K.neg y) = K.mul (K.mul (p K y (dd j)) y) y
    rw [p_neg y j]
    lib_ring

/-- **the odd moments vanish** -/
theorem odd0 (O : ORing K) (j n : Nat) : mu K (dd j + 1) n = K.zero := by
  apply dbl_zero K O
  have a : Sm K n (fun y => p K (K.neg y) (dd j + 1)) K.zero = mu K (dd j + 1) n := by
    rw [Sm_neg K (fun y => p K y (dd j + 1)), show K.neg K.zero = K.zero from by lib_ring]
    rfl
  have b : Sm K n (fun y => p K (K.neg y) (dd j + 1)) K.zero = K.mul (K.neg K.one) (mu K (dd j + 1) n) := by
    unfold mu
    rw [← Sm_smul]
    refine Sm_ext K _ _ (fun y => ?_) _ _
    show K.mul (p K (K.neg y) (dd j)) (K.neg y) = K.mul (K.neg K.one) (K.mul (p K y (dd j)) y)
    rw [p_neg]
    lib_ring
  rw [a] at b
  refine Eq.trans (congrArg (fun z => K.add z (mu K (dd j + 1) n)) b) ?_
  lib_ring

/-! ## combinations of the powers below d -/

inductive Sp : Nat → (R → R) → Prop
  | z (d : Nat) (f : R → R) (h : ∀ y, f y = K.zero) : Sp d f
  | m (d : Nat) (f : R → R) (c : R) (i : Nat) (hi : i < d) (h : ∀ y, f y = K.mul c (p K y i)) : Sp d f
  | a (d : Nat) (f f1 f2 : R → R) (h1 : Sp d f1) (h2 : Sp d f2) (h : ∀ y, f y = K.add (f1 y) (f2 y)) : Sp d f

theorem sp_mono (d : Nat) (f : R → R) (h : Sp K d f) : Sp K (d + 1) f := by
  induction h with
  | z f h => exact .z _ _ h
  | m f c i hi h => exact .m _ _ c i (Nat.lt_succ_of_lt hi) h
  | a f f1 f2 _ _ h i1 i2 => exact .a _ _ f1 f2 i1 i2 h

theorem sp_x (d : Nat) (f : R → R) (h : Sp K d f) : Sp K (d + 1) (fun y => K.mul (f y) y) := by
  induction h with
  | z f h => exact .z _ _ (fun y => by rw [h]; lib_ring)
  | m f c i hi h => exact .m _ _ c (i + 1) (Nat.succ_lt_succ hi) (fun y => by
      rw [h]
      show K.mul (K.mul c (p K y i)) y = K.mul c (K.mul (p K y i) y)
      lib_ring)
  | a f f1 f2 _ _ h i1 i2 => exact .a _ _ _ _ i1 i2 (fun y => by rw [h]; lib_ring)

theorem sp_c (e : R) (d : Nat) (f : R → R) (h : Sp K d f) : Sp K d (fun y => K.mul e (f y)) := by
  induction h with
  | z f h => exact .z _ _ (fun y => by rw [h]; lib_ring)
  | m f c i hi h => exact .m _ _ (K.mul e c) i hi (fun y => by rw [h]; lib_ring)
  | a f f1 f2 _ _ h i1 i2 => exact .a _ _ _ _ i1 i2 (fun y => by rw [h]; lib_ring)

/-- (y + e)^{k+1} = y^{k+1} + (k+1) e y^k + lower powers -/
theorem shift (e : R) : ∀ k, ∃ T, Sp K k T ∧ ∀ y, p K (K.add y e) (k + 1) = K.add (K.add (p K y (k + 1)) (K.mul (K.mul (cN K (k + 1)) e) (p K y k))) (T y)
  | 0 => ⟨fun _ => K.zero, .z _ _ (fun _ => rfl), fun y => by
      show K.mul K.one (K.add y e) = K.add (K.add (K.mul K.one y) (K.mul (K.mul (K.add K.one K.zero) e) K.one)) K.zero
      lib_ring⟩
  | k + 1 => by
    obtain ⟨T, hT, h⟩ := shift e k
    refine ⟨fun y => K.add (K.mul (T y) y) (K.add (K.mul e (T y)) (K.mul (K.mul (K.mul (cN K (k + 1)) e) e) (p K y k))),
      .a _ _ _ _ (sp_x K _ _ hT) (.a _ _ _ _ (sp_mono K _ _ (sp_c K e _ _ hT)) (.m _ _ _ k (Nat.lt_succ_self k) (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl), fun y => ?_⟩
    show K.mul (p K (K.add y e) (k + 1)) (K.add y e) = K.add (K.add (K.mul (K.mul (p K y k) y) y) (K.mul (K.mul (K.add K.one (cN K (k + 1))) e) (K.mul (p K y k) y)))
      (K.add (K.mul (T y) y) (K.add (K.mul e (T y)) (K.mul (K.mul (K.mul (cN K (k + 1)) e) e) (p K y k))))
    rw [h]
    show K.mul (K.add (K.add (K.mul (p K y k) y) _) _) _ = _
    generalize p K y k = q
    generalize T y = t
    generalize cN K (k + 1) = N
    lib_ring

/-! ## bounds -/

variable (O : ORing K)

/-- |x| ≤ b -/
def ab (x b : R) : Prop := O.le x b ∧ O.le (K.neg x) b

theorem ab_nn (x b : R) (h : ab K O x b) : O.le K.zero b := by
  cases O.le_total K.zero x with
  | inl a => exact O.le_trans _ _ _ a h.1
  | inr a => exact O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring)) h.2

theorem ab_add (x y b c : R) (h : ab K O x b) (g : ab K O y c) : ab K O (K.add x y) (K.add b c) :=
  ⟨O.add_le_add _ _ _ _ h.1 g.1, by
    rw [show K.neg (K.add x y) = K.add (K.neg x) (K.neg y) from by lib_ring]
    exact O.add_le_add _ _ _ _ h.2 g.2⟩

theorem ab_mul (t x b : R) (ht : O.le K.zero t) (h : ab K O x b) : ab K O (K.mul t x) (K.mul t b) :=
  ⟨of_cert K O _ _ _ (O.mul_nonneg _ _ ht (to_sub K O _ _ h.1)) (by lib_ring), of_cert K O _ _ _ (O.mul_nonneg _ _ ht (to_sub K O _ _ h.2)) (by lib_ring)⟩

theorem ab_le (x b c : R) (h : ab K O x b) (g : O.le b c) : ab K O x c := ⟨O.le_trans _ _ _ h.1 g, O.le_trans _ _ _ h.2 g⟩

theorem ab_c (c : R) : ∃ C, O.le K.zero C ∧ ∀ x b, ab K O x b → ab K O (K.mul c x) (K.mul C b) := by
  cases O.le_total K.zero c with
  | inl a => exact ⟨c, a, fun x b h => ab_mul K O c x b a h⟩
  | inr a =>
    have a' : O.le K.zero (K.neg c) := of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring)
    refine ⟨K.neg c, a', fun x b h => ?_⟩
    have r := ab_mul K O (K.neg c) x b a' h
    exact ⟨by
      rw [show K.mul c x = K.neg (K.mul (K.neg c) x) from by lib_ring]
      exact r.2, by
      rw [show K.neg (K.mul c x) = K.mul (K.neg c) x from by lib_ring]
      exact r.1⟩

theorem ab_zero (b : R) (h : O.le K.zero b) : ab K O K.zero b := ⟨h, by
  rw [show K.neg K.zero = K.zero from by lib_ring]
  exact h⟩

/-- 2^n -/
def w : Nat → R
  | 0 => K.one
  | n + 1 => K.add (w n) (w n)

/-- 2^n N^j -/
def A (j n : Nat) : R := K.mul (w K n) (p K (cN K (n + 1)) j)

variable (h1 : O.le K.zero K.one)

include h1 in
theorem w_nn : ∀ n, O.le K.zero (w K n)
  | 0 => h1
  | n + 1 => nn_add K O _ _ (w_nn n) (w_nn n)

theorem p_nn (y : R) (h1 : O.le K.zero K.one) (hy : O.le K.zero y) : ∀ j, O.le K.zero (p K y j)
  | 0 => h1
  | j + 1 => O.mul_nonneg _ _ (p_nn y h1 hy j) hy

include h1 in
theorem N_ge (n : Nat) : O.le K.one (cN K (n + 1)) := of_cert K O _ _ _ (B2Box.cN_nn K O h1 n) (by
  show K.add (K.add K.one (cN K n)) (K.neg K.one) = cN K n
  lib_ring)

include h1 in
theorem A_nn (j n : Nat) : O.le K.zero (A K j n) := O.mul_nonneg _ _ (w_nn K O h1 n) (p_nn K O _ h1 (B2Box.cN_nn K O h1 _) j)

/-- |f| ≤ C 2^n N^j -/
def Bd (j : Nat) (f : Nat → R) : Prop := ∃ C, O.le K.zero C ∧ ∀ n, ab K O (f n) (K.mul C (A K j n))
/-- N |f| ≤ C 2^n N^j -/
def Bl (j : Nat) (f : Nat → R) : Prop := Bd K O j (fun n => K.mul (cN K (n + 1)) (f n))

theorem bd_ext (j : Nat) (f g : Nat → R) (h : ∀ n, f n = g n) (b : Bd K O j f) : Bd K O j g := by
  obtain ⟨C, hC, b⟩ := b
  exact ⟨C, hC, fun n => by
    rw [← h]
    exact b n⟩

theorem bd_add (j : Nat) (f g : Nat → R) (hf : Bd K O j f) (hg : Bd K O j g) : Bd K O j (fun n => K.add (f n) (g n)) := by
  obtain ⟨C, hC, b⟩ := hf
  obtain ⟨D, hD, d⟩ := hg
  exact ⟨K.add C D, nn_add K O _ _ hC hD, fun n => by
    rw [show K.mul (K.add C D) (A K j n) = K.add (K.mul C (A K j n)) (K.mul D (A K j n)) from by lib_ring]
    exact ab_add K O _ _ _ _ (b n) (d n)⟩

theorem bd_c (c : R) (j : Nat) (f : Nat → R) (hf : Bd K O j f) : Bd K O j (fun n => K.mul c (f n)) := by
  obtain ⟨C, hC, b⟩ := hf
  obtain ⟨D, hD, d⟩ := ab_c K O c
  exact ⟨K.mul D C, O.mul_nonneg _ _ hD hC, fun n => by
    rw [K.mul_assoc]
    exact d _ _ (b n)⟩

include h1 in
theorem bd_zero (j : Nat) (f : Nat → R) (h : ∀ n, f n = K.zero) : Bd K O j f := ⟨K.one, h1, fun n => by
  rw [h]
  exact ab_zero K O _ (O.mul_nonneg _ _ h1 (A_nn K O h1 j n))⟩

include h1 in
theorem A_up (j n : Nat) : O.le (A K j n) (A K (j + 1) n) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ (A_nn K O h1 j n) (to_sub K O _ _ (N_ge K O h1 n))) (by
    show K.add (K.mul (w K n) (K.mul (p K (cN K (n + 1)) j) (cN K (n + 1)))) (K.neg (K.mul (w K n) (p K (cN K (n + 1)) j))) =
      K.mul (K.mul (w K n) (p K (cN K (n + 1)) j)) (K.add (cN K (n + 1)) (K.neg K.one))
    lib_ring)

include h1 in
theorem bd_up (j : Nat) (f : Nat → R) (hf : Bd K O j f) : ∀ i, Bd K O (j + i) f
  | 0 => hf
  | i + 1 => by
    obtain ⟨C, hC, b⟩ := bd_up j f hf i
    exact ⟨C, hC, fun n => ab_le K O _ _ _ (b n) (of_cert K O _ _ _ (O.mul_nonneg _ _ hC (to_sub K O _ _ (A_up K O h1 (j + i) n))) (by
      show K.add (K.mul C (A K (j + i + 1) n)) _ = _
      lib_ring))⟩

include h1 in
/-- a bound of degree j is a lower order term at degree j + 1 -/
theorem bd_bl (j : Nat) (f : Nat → R) (hf : Bd K O j f) : Bl K O (j + 1) f := by
  obtain ⟨C, hC, b⟩ := hf
  exact ⟨C, hC, fun n => by
    rw [show K.mul C (A K (j + 1) n) = K.mul (cN K (n + 1)) (K.mul C (A K j n)) from by
      show K.mul C (K.mul (w K n) (K.mul (p K (cN K (n + 1)) j) (cN K (n + 1)))) = K.mul (cN K (n + 1)) (K.mul C (K.mul (w K n) (p K (cN K (n + 1)) j)))
      lib_ring]
    exact ab_mul K O _ _ _ (B2Box.cN_nn K O h1 _) (b n)⟩

theorem bl_add (j : Nat) (f g : Nat → R) (hf : Bl K O j f) (hg : Bl K O j g) : Bl K O j (fun n => K.add (f n) (g n)) :=
  bd_ext K O j _ _ (fun n => by
    show K.add (K.mul (cN K (n + 1)) (f n)) (K.mul (cN K (n + 1)) (g n)) = K.mul (cN K (n + 1)) (K.add (f n) (g n))
    lib_ring) (bd_add K O j _ _ hf hg)

theorem bl_c (c : R) (j : Nat) (f : Nat → R) (hf : Bl K O j f) : Bl K O j (fun n => K.mul c (f n)) :=
  bd_ext K O j _ _ (fun n => by
    show K.mul c (K.mul (cN K (n + 1)) (f n)) = K.mul (cN K (n + 1)) (K.mul c (f n))
    lib_ring) (bd_c K O c j _ hf)

theorem bl_ext (j : Nat) (f g : Nat → R) (h : ∀ n, f n = g n) (b : Bl K O j f) : Bl K O j g :=
  bd_ext K O j _ _ (fun n => by rw [h]) b

include h1 in
/-- a lower order term is bounded -/
theorem bl_bd (j : Nat) (f : Nat → R) (hf : Bl K O j f) : Bd K O j f := by
  obtain ⟨C, hC, b⟩ := hf
  have one : ∀ (x : R) (n : Nat) (c : R), O.le K.zero c → O.le (K.mul (cN K (n + 1)) x) c → O.le x c := fun x n c hc h => by
    cases O.le_total K.zero x with
    | inl a => exact O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 n) a) (by
        show K.add (K.mul (K.add K.one (cN K n)) x) (K.neg x) = K.mul (cN K n) x
        lib_ring)) h
    | inr a => exact O.le_trans _ _ _ a hc
  exact ⟨C, hC, fun n => by
    have c0 := O.mul_nonneg _ _ hC (A_nn K O h1 j n)
    refine ⟨one _ n _ c0 (b n).1, one _ n _ c0 ?_⟩
    rw [show K.mul (cN K (n + 1)) (K.neg (f n)) = K.neg (K.mul (cN K (n + 1)) (f n)) from by lib_ring]
    exact (b n).2⟩

/-! ## the leading term -/

include h1 in
/-- x^i ≤ (x+1)^i and (x+1)^{i+1} − x^{i+1} ≤ (i+1) (x+1)^i -/
theorem bern (x : R) (hx : O.le K.zero x) : ∀ i, O.le (p K x i) (p K (K.add K.one x) i) ∧
    O.le (K.add (p K (K.add K.one x) (i + 1)) (K.neg (p K x (i + 1)))) (K.mul (cN K (i + 1)) (p K (K.add K.one x) i))
  | 0 => ⟨O.le_refl _, of_cert K O _ _ _ (O.le_refl K.zero) (by
      show K.add (K.mul (K.add K.one K.zero) K.one) (K.neg (K.add (K.mul K.one (K.add K.one x)) (K.neg (K.mul K.one x)))) = K.zero
      lib_ring)⟩
  | i + 1 => by
    have b := bern x hx i
    have q := p_nn K O _ h1 (nn_add K O _ _ h1 hx) i
    have m : O.le (p K x (i + 1)) (p K (K.add K.one x) (i + 1)) := by
      refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ b.1) hx) q) ?_
      show K.add (K.mul (p K (K.add K.one x) i) (K.add K.one x)) (K.neg (K.mul (p K x i) x)) = _
      lib_ring
    refine ⟨m, ?_⟩
    have s := O.mul_nonneg _ _ (to_sub K O _ _ b.2) (nn_add K O _ _ h1 hx)
    have t := to_sub K O _ _ m
    refine of_cert K O _ _ _ (nn_add K O _ _ s t) ?_
    show K.add (K.mul (K.add K.one (cN K (i + 1))) (K.mul (p K (K.add K.one x) i) (K.add K.one x)))
        (K.neg (K.add (K.mul (K.mul (p K (K.add K.one x) i) (K.add K.one x)) (K.add K.one x)) (K.neg (K.mul (K.mul (p K x i) x) x)))) =
      K.add (K.mul (K.add (K.mul (cN K (i + 1)) (p K (K.add K.one x) i)) (K.neg (K.add (K.mul (p K (K.add K.one x) i) (K.add K.one x)) (K.neg (K.mul (p K x i) x))))) (K.add K.one x))
        (K.add (K.mul (p K (K.add K.one x) i) (K.add K.one x)) (K.neg (K.mul (p K x i) x)))
    generalize p K (K.add K.one x) i = a
    generalize p K x i = c
    generalize cN K (i + 1) = N
    lib_ring

/-- (2j−1)!! -/
def oc : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (cN K (dd j + 1)) (oc j)

include h1 in
theorem oc_nn : ∀ j, O.le K.zero (oc K j)
  | 0 => h1
  | j + 1 => O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (oc_nn j)

/-- the error of the moment 2j -/
def er (j n : Nat) : R := K.add (mu K (dd j) n) (K.neg (K.mul (oc K j) (A K j n)))

theorem half_cases : ∀ i, ∃ l, i = dd l ∨ i = dd l + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | i + 1 => by
    obtain ⟨l, h⟩ := half_cases i
    cases h with
    | inl h => exact ⟨l, Or.inr (by rw [h])⟩
    | inr h => exact ⟨l + 1, Or.inl (by rw [h]; rfl)⟩

theorem dd_mono : ∀ l d, dd l ≤ dd (l + d)
  | _, 0 => Nat.le_refl _
  | l, d + 1 => Nat.le_trans (dd_mono l d) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))

theorem dd_lt (l j : Nat) (h : dd l < dd j) : l < j := by
  cases Nat.lt_or_ge l j with
  | inl a => exact a
  | inr a =>
    obtain ⟨d, e⟩ := LibNatSub.le_ex a
    rw [e] at h
    exact absurd h (Nat.not_lt_of_le (dd_mono j d))

include h1 in
/-- a combination of powers below 2j is a lower order term -/
theorem low (j : Nat) (hb : ∀ l, l < j → Bd K O l (mu K (dd l))) (T : R → R) (d : Nat) (hd : d = dd j) (h : Sp K d T) : Bl K O j (fun n => Sm K n T K.zero) := by
  have z0 : ∀ f : R → R, (∀ y, f y = K.zero) → ∀ n, Sm K n f K.zero = K.zero := fun f hf n => by
    have e := Sm_smul K K.zero f n K.zero
    rw [Sm_ext K f (fun y => K.mul K.zero (f y)) (fun y => by rw [hf]; lib_ring), e]
    lib_ring
  induction h with
  | z f h => exact bd_zero K O h1 j _ (fun n => by
      show K.mul (cN K (n + 1)) (Sm K n f K.zero) = K.zero
      rw [z0 f h n]
      lib_ring)
  | m f c i hi h =>
    have e : ∀ n, K.mul c (mu K i n) = Sm K n f K.zero := fun n => ((Sm_ext K _ _ h n K.zero).trans (Sm_smul K c (fun y => p K y i) n K.zero)).symm
    refine bl_ext K O j _ _ e (bl_c K O c j _ ?_)
    obtain ⟨l, hl⟩ := half_cases i
    cases hl with
    | inl hl =>
      rw [hl, hd] at hi
      have lj := dd_lt l j hi
      obtain ⟨k, hk⟩ := LibNatSub.le_ex lj
      have b := bd_up K O h1 (l + 1) _ (bd_bl K O h1 l _ (hb l lj)) k
      rw [hl, hk]
      exact b
    | inr hl =>
      rw [hl]
      exact bd_zero K O h1 j _ (fun n => by rw [odd0 K O l n]; lib_ring)
  | a f f1 f2 _ _ h i1 i2 =>
    exact bl_ext K O j _ _ (fun n => ((Sm_ext K _ _ h n K.zero).trans (Sm_add K f1 f2 n K.zero)).symm) (bl_add K O j _ _ i1 i2)

/-- the recursion of the even moments -/
theorem rec2 (j : Nat) : ∃ T, Sp K (dd j) T ∧ ∀ n, mu K (dd (j + 1)) (n + 1) =
    K.mul (cN K (n + 1)) (K.add (K.mul (K.add (cN K (dd j + 1)) (cN K (dd j + 1))) (mu K (dd j) n)) (Sm K n T K.zero)) := by
  obtain ⟨T, hT, h⟩ := shift K K.one (dd j)
  obtain ⟨T', hT', h'⟩ := shift K (K.neg K.one) (dd j)
  refine ⟨fun y => K.add (T y) (K.mul (K.neg K.one) (T' y)), .a _ _ _ _ hT (sp_c K _ _ _ hT') (fun _ => rfl), fun n => ?_⟩
  have s := stein K (fun y => p K y (dd j + 1)) n K.zero
  have e : Sm K (n + 1) (fun y => K.mul (K.add y (K.neg K.zero)) (p K y (dd j + 1))) K.zero = mu K (dd (j + 1)) (n + 1) :=
    Sm_ext K _ _ (fun y => by
      show K.mul _ (p K y (dd j + 1)) = K.mul (p K y (dd j + 1)) y
      lib_ring) _ _
  rw [← e, s, Sm_tr, Sm_tr, Sm_ext K _ _ h, Sm_ext K _ _ h', Sm_add, Sm_add, Sm_add, Sm_add, Sm_smul, Sm_smul, Sm_add, Sm_smul]
  refine congrArg (K.mul (cN K (n + 1))) ?_
  show _ = K.add (K.mul _ (Sm K n (fun y => p K y (dd j)) K.zero)) _
  generalize Sm K n (fun y => p K y (dd j)) K.zero = a
  generalize Sm K n (fun y => p K y (dd j + 1)) K.zero = b
  generalize Sm K n T K.zero = c
  generalize Sm K n T' K.zero = d
  lib_ring

include h1 in
/-- N times a lower order term, moved by one step -/
theorem step_bl (j : Nat) (h : Nat → R) (hh : Bl K O j h) (f : Nat → R) (f0 : f 0 = K.zero) (fs : ∀ n, f (n + 1) = K.mul (cN K (n + 1)) (h n)) :
    Bl K O (j + 1) f := by
  obtain ⟨C, hC, b⟩ := hh
  refine ⟨C, hC, fun n => ?_⟩
  cases n with
  | zero =>
    show ab K O (K.mul (cN K 1) (f 0)) _
    rw [f0, show K.mul (cN K 1) K.zero = K.zero from by lib_ring]
    exact ab_zero K O _ (O.mul_nonneg _ _ hC (A_nn K O h1 _ _))
  | succ n =>
    show ab K O (K.mul (K.add K.one (cN K (n + 1))) (f (n + 1))) (K.mul C (K.mul (K.add (w K n) (w K n)) (K.mul (p K (K.add K.one (cN K (n + 1))) j) (K.add K.one (cN K (n + 1))))))
    rw [fs, show K.mul (K.add K.one (cN K (n + 1))) (K.mul (cN K (n + 1)) (h n)) = K.mul (K.add K.one (cN K (n + 1))) (K.mul (cN K (n + 1)) (h n)) from rfl]
    have n0 := B2Box.cN_nn K O h1 (n + 1)
    have M0 := nn_add K O _ _ h1 n0
    refine ab_le K O _ _ _ (ab_mul K O _ _ _ M0 (b n)) ?_
    have m := to_sub K O _ _ (bern K O h1 _ n0 j).1
    have t := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hC (w_nn K O h1 n)) M0) m
    have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hC (w_nn K O h1 n)) M0) (p_nn K O _ h1 M0 j)
    refine of_cert K O _ _ _ (nn_add K O _ _ t t2) ?_
    show K.add _ (K.neg (K.mul (K.add K.one (cN K (n + 1))) (K.mul C (K.mul (w K n) (p K (cN K (n + 1)) j))))) = _
    generalize p K (cN K (n + 1)) j = a
    generalize p K (K.add K.one (cN K (n + 1))) j = c
    generalize cN K (n + 1) = N
    lib_ring

include h1 in
/-- the change of the leading term under one step is of lower order -/
theorem step_A (j : Nat) (z : Nat → R) (z0 : z 0 = K.neg (A K (j + 1) 0))
    (zs : ∀ n, z (n + 1) = K.mul (w K (n + 1)) (K.add (p K (cN K (n + 1)) (j + 1)) (K.neg (p K (cN K (n + 2)) (j + 1))))) : Bl K O (j + 1) z := by
  have p1 : ∀ i, p K (K.add K.one K.zero) i = K.one := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      show K.mul (p K (K.add K.one K.zero) i) (K.add K.one K.zero) = K.one
      rw [ih]
      lib_ring
  have c1 := B2Box.cN_nn K O h1 (j + 1)
  refine ⟨cN K (j + 1), c1, fun n => ?_⟩
  cases n with
  | zero =>
    show ab K O (K.mul (K.add K.one K.zero) (z 0)) (K.mul (K.add K.one (cN K j)) (K.mul K.one (p K (K.add K.one K.zero) (j + 1))))
    rw [z0]
    show ab K O (K.mul (K.add K.one K.zero) (K.neg (K.mul K.one (p K (K.add K.one K.zero) (j + 1))))) _
    rw [p1]
    have j0 := B2Box.cN_nn K O h1 j
    exact ⟨of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ h1 h1) j0) (by lib_ring), of_cert K O _ _ _ j0 (by lib_ring)⟩
  | succ n =>
    have n0 := B2Box.cN_nn K O h1 (n + 1)
    have M0 := nn_add K O _ _ h1 n0
    have b := bern K O h1 _ n0
    have wn := w_nn K O h1 (n + 1)
    have u := O.mul_nonneg _ _ (O.mul_nonneg _ _ wn M0) (to_sub K O _ _ (b j).2)
    have v := O.mul_nonneg _ _ (O.mul_nonneg _ _ wn M0) (to_sub K O _ _ (b (j + 1)).1)
    have r := O.mul_nonneg _ _ (O.mul_nonneg _ _ c1 wn) (p_nn K O _ h1 M0 (j + 1))
    show ab K O (K.mul (K.add K.one (cN K (n + 1))) (z (n + 1))) (K.mul (cN K (j + 1)) (K.mul (w K (n + 1)) (p K (K.add K.one (cN K (n + 1))) (j + 1))))
    rw [zs]
    show ab K O (K.mul (K.add K.one (cN K (n + 1))) (K.mul (w K (n + 1)) (K.add (p K (cN K (n + 1)) (j + 1)) (K.neg (p K (K.add K.one (cN K (n + 1))) (j + 1)))))) _
    constructor
    · refine of_cert K O _ _ _ (nn_add K O _ _ v r) ?_
      generalize p K (cN K (n + 1)) (j + 1) = a
      generalize p K (K.add K.one (cN K (n + 1))) (j + 1) = c
      lib_ring
    · refine of_cert K O _ _ _ u ?_
      rw [show p K (K.add K.one (cN K (n + 1))) (j + 1) = K.mul (p K (K.add K.one (cN K (n + 1))) j) (K.add K.one (cN K (n + 1))) from rfl]
      generalize p K (cN K (n + 1)) (j + 1) = a
      generalize p K (K.add K.one (cN K (n + 1))) j = c
      lib_ring

include h1 in
theorem bd_A (j : Nat) (c : R) (hc : O.le K.zero c) : Bd K O j (fun n => K.mul c (A K j n)) := ⟨c, hc, fun n => by
  have a := O.mul_nonneg _ _ hc (A_nn K O h1 j n)
  exact ⟨O.le_refl _, of_cert K O _ _ _ (nn_add K O _ _ a a) (by
    show K.add (K.mul c (A K j n)) (K.neg (K.neg (K.mul c (A K j n)))) = _
    lib_ring)⟩⟩

include h1 in
theorem all (j : Nat) : (∀ l, l < j → Bd K O l (mu K (dd l))) ∧ Bl K O j (er K j) := by
  have bdOf : ∀ j, Bl K O j (er K j) → Bd K O j (mu K (dd j)) := fun j h =>
    bd_ext K O j _ _ (fun n => by
      show K.add (K.add (mu K (dd j) n) (K.neg (K.mul (oc K j) (A K j n)))) (K.mul (oc K j) (A K j n)) = mu K (dd j) n
      lib_ring) (bd_add K O j _ _ (bl_bd K O h1 j _ h) (bd_A K O h1 j _ (oc_nn K O h1 j)))
  induction j with
  | zero =>
    refine ⟨fun l h => absurd h (Nat.not_lt_zero l), bd_zero K O h1 0 _ (fun n => ?_)⟩
    have e : ∀ n x, Sm K n (fun y => p K y 0) x = w K n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro x
        show K.add (Sm K n _ _) (Sm K n _ _) = K.add (w K n) (w K n)
        rw [ih, ih]
    show K.mul (cN K (n + 1)) (K.add (Sm K n (fun y => p K y 0) K.zero) (K.neg (K.mul K.one (K.mul (w K n) K.one)))) = K.zero
    rw [e]
    lib_ring
  | succ j ih =>
    have hb : ∀ l, l < j + 1 → Bd K O l (mu K (dd l)) := fun l h => by
      cases Nat.lt_or_ge l j with
      | inl a => exact ih.1 l a
      | inr a =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ h) a]
        exact bdOf j ih.2
    refine ⟨hb, ?_⟩
    obtain ⟨T, hT, hr⟩ := rec2 K j
    have lowT := low K O h1 j ih.1 T (dd j) rfl hT
    let h : Nat → R := fun n => K.add (K.mul (K.add (cN K (dd j + 1)) (cN K (dd j + 1))) (er K j n)) (Sm K n T K.zero)
    have hh : Bl K O j h := bl_add K O j _ _ (bl_c K O _ j _ ih.2) lowT
    let f : Nat → R := fun n => Nat.rec K.zero (fun n _ => K.mul (cN K (n + 1)) (h n)) n
    let z : Nat → R := fun n => Nat.rec (K.neg (A K (j + 1) 0)) (fun n _ => K.mul (w K (n + 1)) (K.add (p K (cN K (n + 1)) (j + 1)) (K.neg (p K (cN K (n + 2)) (j + 1))))) n
    have bf : Bl K O (j + 1) f := step_bl K O h1 j h hh f rfl (fun _ => rfl)
    have bz : Bl K O (j + 1) z := step_A K O h1 j z rfl (fun _ => rfl)
    refine bl_ext K O (j + 1) _ _ (fun n => ?_) (bl_add K O (j + 1) _ _ bf (bl_c K O (oc K (j + 1)) (j + 1) _ bz))
    cases n with
    | zero =>
      show K.add K.zero (K.mul (oc K (j + 1)) (K.neg (A K (j + 1) 0))) = K.add (K.mul (p K K.zero (dd j + 1)) K.zero) (K.neg (K.mul (oc K (j + 1)) (A K (j + 1) 0)))
      lib_ring
    | succ n =>
      show K.add (K.mul (cN K (n + 1)) (h n)) (K.mul (oc K (j + 1)) (K.mul (w K (n + 1)) (K.add (p K (cN K (n + 1)) (j + 1)) (K.neg (p K (cN K (n + 2)) (j + 1)))))) =
        K.add (mu K (dd (j + 1)) (n + 1)) (K.neg (K.mul (oc K (j + 1)) (K.mul (w K (n + 1)) (p K (cN K (n + 2)) (j + 1)))))
      rw [hr]
      show K.add (K.mul (cN K (n + 1)) (K.add (K.mul (K.add (cN K (dd j + 1)) (cN K (dd j + 1))) (K.add (mu K (dd j) n) (K.neg (K.mul (oc K j) (K.mul (w K n) (p K (cN K (n + 1)) j)))))) (Sm K n T K.zero)))
          (K.mul (K.mul (cN K (dd j + 1)) (oc K j)) (K.mul (K.add (w K n) (w K n)) (K.add (K.mul (p K (cN K (n + 1)) j) (cN K (n + 1))) (K.neg (p K (cN K (n + 2)) (j + 1)))))) =
        K.add (K.mul (cN K (n + 1)) (K.add (K.mul (K.add (cN K (dd j + 1)) (cN K (dd j + 1))) (mu K (dd j) n)) (Sm K n T K.zero)))
          (K.neg (K.mul (K.mul (cN K (dd j + 1)) (oc K j)) (K.mul (K.add (w K n) (w K n)) (p K (cN K (n + 2)) (j + 1)))))
      generalize p K (cN K (n + 2)) (j + 1) = q
      generalize p K (cN K (n + 1)) j = a
      generalize Sm K n T K.zero = t
      generalize mu K (dd j) n = m
      generalize cN K (n + 1) = N
      generalize cN K (dd j + 1) = d
      generalize oc K j = o
      generalize w K n = v
      lib_ring

include h1 in
/-- **the moments of the sum of n signs**: N |μ_{2j}(n) − (2j−1)!! 2^n N^j| ≤ C 2^n N^j, and all odd moments are 0 -/
theorem lead (j : Nat) : ∃ C, O.le K.zero C ∧ ∀ n, ab K O (K.mul (cN K (n + 1)) (K.add (mu K (dd j) n) (K.neg (K.mul (oc K j) (A K j n))))) (K.mul C (A K j n)) :=
  (all K O h1 j).2

/-- the sum over signs is monotone -/
theorem Sm_nn (g : R → R) (h : ∀ y, O.le K.zero (g y)) : ∀ n x, O.le K.zero (Sm K n g x)
  | 0, x => h x
  | n + 1, _ => nn_add K O _ _ (Sm_nn g h n _) (Sm_nn g h n _)

end RadMom

#print axioms RadMom.stein
#print axioms RadMom.odd0
#print axioms RadMom.rec2
#print axioms RadMom.lead
#print axioms RadMom.Sm_nn
