/-
  ym/GKS2 — T45, cycle 16 (towards GKS II for ℤ₂ gauge theory): monomials under the doubling change of variables.

  Link fields c, s (Bool lists); c' = zx s c is the field with u'_l = u_l(s) · u_l(c).
    sgn_bx        sgn (b xor b') = sgn b · sgn b'
    mono_zx       mono n (s ⊙ c) = mono n s · mono n c,  s ⊙ c = zx s (not c)  (lists of equal length)
    mono_sq       mono n s · mono n s = 1
    mono_pm       monomials are ±1;  prodQ'_double: w(c) w(s⊙c) = Π_q [(a² + b² U_q(s)) + ab (1 + U_q(s)) U_q(c)]
    dbl_nn        those coefficients are ≥ 0 when 0 ≤ b ≤ a
    gks2          GKS II: Σ_{c,c'} A(c)B(c') w w' ≤ Σ_{c,c'} A(c)B(c) w w', i.e. ⟨A⟩⟨B⟩ ≤ ⟨AB⟩, any lattice, any dimension
  With ChangeVar2D.sum_xor (Σ_s G (zx s c) = Σ_s G s) the doubled difference is
  Σ_s (1 − W_B(s)) Σ_c W_A W_B(c) Π_q [(a² + b² U_q(s)) + ab (1 + U_q(s)) U_q(c)], a sum of GKS I terms.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GKS
import ym.ChangeVar2D
import BridgeChain

namespace GKS2

open YMChain LinkIntegral GKS ChangeVar2D

variable {R : Type} (K : DetChain.CRing R)

/-- The group law of signs in the Bool encoding (true ↦ +1): `b ⊙ b' = b xor (not b')`. -/
theorem sgn_bx (a b : Bool) : sgn K (bx a (!b)) = K.mul (sgn K a) (sgn K b) := by
  cases a <;> cases b
  · show K.one = K.mul (K.neg K.one) (K.neg K.one)
    rw [negone_sq]
  · show K.neg K.one = K.mul (K.neg K.one) K.one
    rw [K.mul_comm, K.one_mul]
  · show K.neg K.one = K.mul K.one (K.neg K.one)
    rw [K.one_mul]
  · show K.one = K.mul K.one K.one
    rw [K.one_mul]

def notL (c : List Bool) : List Bool := c.map (fun b => !b)

theorem pwR_mul (x y : R) : ∀ k, pwR K (K.mul x y) k = K.mul (pwR K x k) (pwR K y k)
  | 0 => (K.one_mul K.one).symm
  | k + 1 => by
    show K.mul (pwR K (K.mul x y) k) (K.mul x y) = K.mul (K.mul (pwR K x k) x) (K.mul (pwR K y k) y)
    rw [pwR_mul x y k, mul_mid4 K]

theorem mono_zx : ∀ (n : List Nat) (s c : List Bool), s.length = c.length →
    mono K n (zx s (notL c)) = K.mul (mono K n s) (mono K n c)
  | [], _, _, _ => (K.one_mul K.one).symm
  | _ :: _, [], [], _ => (K.one_mul K.one).symm
  | k :: n, a :: s, b :: c, h => by
    show K.mul (pwR K (sgn K (bx a (!b))) k) (mono K n (zx s (notL c)))
      = K.mul (K.mul (pwR K (sgn K a) k) (mono K n s)) (K.mul (pwR K (sgn K b) k) (mono K n c))
    rw [mono_zx n s c (Nat.succ.inj h), sgn_bx, pwR_mul, mul_mid4 K]
  | _ :: _, [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], h => absurd h Nat.noConfusion

theorem sgn_sq (b : Bool) : K.mul (sgn K b) (sgn K b) = K.one := by
  cases b
  · exact negone_sq K
  · exact K.one_mul K.one

theorem mono_sq : ∀ (n : List Nat) (s : List Bool), K.mul (mono K n s) (mono K n s) = K.one
  | [], _ => K.one_mul K.one
  | _ :: _, [] => K.one_mul K.one
  | k :: n, a :: s => by
    show K.mul (K.mul (pwR K (sgn K a) k) (mono K n s)) (K.mul (pwR K (sgn K a) k) (mono K n s)) = K.one
    rw [mul_mid4 K, ← pwR_mul, sgn_sq, pw_one', mono_sq n s, K.one_mul]

/-- Monomials take the values ±1. -/
theorem mono_pm : ∀ (n : List Nat) (s : List Bool), mono K n s = K.one ∨ mono K n s = K.neg K.one
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inl rfl
  | k :: n, a :: s => by
    show K.mul (pwR K (sgn K a) k) (mono K n s) = K.one ∨ K.mul (pwR K (sgn K a) k) (mono K n s) = K.neg K.one
    have hp : pwR K (sgn K a) k = K.one ∨ pwR K (sgn K a) k = K.neg K.one := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        show K.mul (pwR K (sgn K a) k) (sgn K a) = K.one ∨ K.mul (pwR K (sgn K a) k) (sgn K a) = K.neg K.one
        cases a with
        | true => cases ih with
          | inl h => exact Or.inl (by rw [h]; exact K.one_mul K.one)
          | inr h => exact Or.inr (by rw [h]; show K.mul (K.neg K.one) K.one = _; rw [K.mul_comm, K.one_mul])
        | false => cases ih with
          | inl h => exact Or.inr (by rw [h]; exact K.one_mul _)
          | inr h => exact Or.inl (by rw [h]; exact negone_sq K)
    cases hp with
    | inl h => rw [h, K.one_mul]; exact mono_pm n s
    | inr h =>
      rw [h, DetChain.neg_mul_left, K.one_mul]
      cases mono_pm n s with
      | inl h' => exact Or.inr (by rw [h'])
      | inr h' => exact Or.inl (by rw [h', DetChain.neg_neg'])

/-- The doubled plaquette list for a fixed `s`. -/
def dbl (s : List Bool) : List (List Nat × R × R) → List (List Nat × R × R)
  | [] => []
  | (q, a, b) :: P => (q, K.add (K.mul a a) (K.mul (K.mul b b) (mono K q s)),
      K.mul (K.mul a b) (K.add K.one (mono K q s))) :: dbl s P

theorem prodQ'_double (s c : List Bool) (hsc : s.length = c.length) : ∀ P : List (List Nat × R × R),
    K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))) = prodQ' K (dbl K s P) c
  | [] => K.one_mul K.one
  | (q, a, b) :: P => by
    show K.mul (K.mul (K.add a (K.mul b (mono K q c))) (prodQ' K P c))
        (K.mul (K.add a (K.mul b (mono K q (zx s (notL c))))) (prodQ' K P (zx s (notL c))))
      = K.mul (K.add (K.add (K.mul a a) (K.mul (K.mul b b) (mono K q s)))
          (K.mul (K.mul (K.mul a b) (K.add K.one (mono K q s))) (mono K q c))) (prodQ' K (dbl K s P) c)
    rw [mul_mid4 K, prodQ'_double s c hsc P, mono_zx K q s c hsc, K.mul_comm (mono K q s) (mono K q c),
      doubled_factor K a b (mono K q c) (mono K q s) (mono_sq K q c)]

variable (O : ORing K)

theorem nn_add (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) := by
  have := O.add_le_add _ _ _ _ hx hy; rw [K.zero_add] at this; exact this

/-- Coefficients of the doubled list are nonnegative when `0 ≤ b ≤ a`. -/
theorem dbl_nn (h1 : O.le K.zero K.one) (s : List Bool) (L : Nat) : ∀ P : List (List Nat × R × R),
    (∀ t, memL t P → t.1.length = L ∧ O.le K.zero t.2.2 ∧ O.le t.2.2 t.2.1) →
    ∀ t, memL t (dbl K s P) → t.1.length = L ∧ O.le K.zero t.2.1 ∧ O.le K.zero t.2.2
  | [], _, _, h => absurd h (fun z => z)
  | (q, a, b) :: P, hP, t, ht => by
    obtain ⟨hq, hb0, hba0⟩ := hP (q, a, b) (Or.inl rfl)
    have hb : O.le K.zero b := hb0
    have hba : O.le b a := hba0
    have ha : O.le K.zero a := O.le_trans _ _ _ hb hba
    cases ht with
    | inr h' => exact dbl_nn h1 s L P (fun u hu => hP u (Or.inr hu)) t h'
    | inl e =>
      rw [e]
      refine ⟨hq, ?_, ?_⟩
      · show O.le K.zero (K.add (K.mul a a) (K.mul (K.mul b b) (mono K q s)))
        cases mono_pm K q s with
        | inl hS => rw [hS, K.mul_comm (K.mul b b) K.one, K.one_mul]
                    exact nn_add K O _ _ (O.mul_nonneg _ _ ha ha) (O.mul_nonneg _ _ hb hb)
        | inr hS =>
          rw [hS, mul_neg' K, K.mul_comm (K.mul b b) K.one, K.one_mul]
          -- b b ≤ a b ≤ a a
          have h2a : O.le (K.mul b b) (K.mul a b) := O.mul_le_mul_right _ _ b hba hb
          have h2b : O.le (K.mul b a) (K.mul a a) := O.mul_le_mul_right _ _ a hba ha
          rw [K.mul_comm b a] at h2b
          have h2 : O.le (K.mul b b) (K.mul a a) := O.le_trans _ _ _ h2a h2b
          have := O.add_le_add _ _ _ _ h2 (O.le_refl (K.neg (K.mul b b)))
          rw [K.add_neg] at this
          exact this
      · show O.le K.zero (K.mul (K.mul a b) (K.add K.one (mono K q s)))
        cases mono_pm K q s with
        | inl hS => rw [hS]; exact O.mul_nonneg _ _ (O.mul_nonneg _ _ ha hb) (nn_add K O _ _ h1 h1)
        | inr hS => rw [hS, K.add_neg, DetChain.mul_zero]; exact O.le_refl _
where
  mul_neg' (K : DetChain.CRing R) (x y : R) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
    rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]

/-- **GKS II.** For plaquette weights `a + b U` with `0 ≤ b ≤ a` and monomials `A`, `B` (exponent lists of length L):
    `Σ_{c,c'} A(c) B(c') w(c) w(c') ≤ Σ_{c,c'} A(c) B(c) w(c) w(c')`, i.e. `⟨A⟩⟨B⟩ ≤ ⟨A B⟩`. -/
theorem gks2 (h1 : O.le K.zero K.one) (L : Nat) (P : List (List Nat × R × R))
    (hP : ∀ t, memL t P → t.1.length = L ∧ O.le K.zero t.2.2 ∧ O.le t.2.2 t.2.1)
    (nA nB : List Nat) (hA : nA.length = L) (hB : nB.length = L) :
    O.le (sumK K (fun c => sumK K (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c'))
            (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)) (bools L))
         (sumK K (fun c => sumK K (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c))
            (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)) (bools L)) := by
  -- Z c s = A(c)B(c) (1 − B(s)) w(c) w(s⊙c)
  let Z : List Bool → List Bool → R := fun c s => K.mul (K.mul (K.mul (mono K nA c) (mono K nB c))
      (K.add K.one (K.neg (mono K nB s)))) (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))))
  have hlen : ∀ c, memL c (bools L) → (notL c).length = L := fun c hc => by
    show (c.map (fun b => !b)).length = L
    rw [len_map3]; exact mem_bools_len L c hc
  -- rewrite both inner sums with c' = s ⊙ c and compare pointwise
  have hX : ∀ c, memL c (bools L) →
      sumK K (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c)) (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)
        = K.add (sumK K (fun s => K.mul (K.mul (mono K nA c) (mono K nB (zx s (notL c))))
              (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))))) (bools L))
            (sumK K (Z c) (bools L)) := fun c hc => by
    rw [← sum_xor K L (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c)) (K.mul (prodQ' K P c) (prodQ' K P c')))
      (notL c) (hlen c hc), ← sumK_add]
    refine sumK_ext_mem K _ _ (bools L) (fun s hs => ?_)
    have hsl : s.length = c.length := (mem_bools_len L s hs).trans (mem_bools_len L c hc).symm
    show K.mul (K.mul (mono K nA c) (mono K nB c)) (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))))
      = K.add (K.mul (K.mul (mono K nA c) (mono K nB (zx s (notL c)))) (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c)))))
          (K.mul (K.mul (K.mul (mono K nA c) (mono K nB c)) (K.add K.one (K.neg (mono K nB s))))
            (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c)))))
    rw [mono_zx K nB s c hsl, ← DetChain.right_distrib, K.distrib (K.mul (mono K nA c) (mono K nB c)), K.mul_comm _ K.one,
      K.one_mul]
    congr 1
    -- A·(B(s)B(c)) + (AB(c) + AB(c)(−B(s))) = AB(c)
    rw [Sym2Local'.mul_neg K, ← K.add_assoc, K.add_comm (K.mul (mono K nA c) (K.mul (mono K nB s) (mono K nB c))),
      K.add_assoc]
    have e : K.mul (mono K nA c) (K.mul (mono K nB s) (mono K nB c)) = K.mul (K.mul (mono K nA c) (mono K nB c)) (mono K nB s) := by
      rw [K.mul_comm (mono K nB s) (mono K nB c), K.mul_assoc]
    rw [e, K.add_neg, DetChain.add_zero']
  have hY : ∀ c, memL c (bools L) →
      sumK K (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c')) (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)
        = sumK K (fun s => K.mul (K.mul (mono K nA c) (mono K nB (zx s (notL c))))
              (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))))) (bools L) := fun c hc =>
    (sum_xor K L (fun c' => K.mul (K.mul (mono K nA c) (mono K nB c')) (K.mul (prodQ' K P c) (prodQ' K P c')))
      (notL c) (hlen c hc)).symm
  rw [sumK_ext_mem K _ _ (bools L) hX, sumK_ext_mem K _ _ (bools L) hY, sumK_add]
  -- Σ_c Σ_s Z ≥ 0
  have hZ : O.le K.zero (sumK K (fun c => sumK K (Z c) (bools L)) (bools L)) := by
    rw [sumK_swap]
    refine zero_le_sum' K O _ (bools L) (fun s hs => ?_)
    have e : ∀ c, memL c (bools L) → Z c s
        = K.mul (K.add K.one (K.neg (mono K nB s))) (K.mul (mono K (zadd nA nB) c) (prodQ' K (dbl K s P) c)) := fun c hc => by
      have hsl : s.length = c.length := (mem_bools_len L s hs).trans (mem_bools_len L c hc).symm
      show K.mul (K.mul (K.mul (mono K nA c) (mono K nB c)) (K.add K.one (K.neg (mono K nB s))))
          (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c)))) = _
      rw [prodQ'_double K s c hsl, mono_mul K nA nB c (hA.trans hB.symm), K.mul_comm (mono K (zadd nA nB) c),
        K.mul_assoc, K.mul_comm (K.add K.one (K.neg (mono K nB s)))]
    rw [sumK_ext_mem K _ _ (bools L) e, ← mul_sumK]
    have hB1 : O.le K.zero (K.add K.one (K.neg (mono K nB s))) := by
      cases mono_pm K nB s with
      | inl h => rw [h, K.add_neg]; exact O.le_refl _
      | inr h => rw [h, DetChain.neg_neg']; exact nn_add K O _ _ h1 h1
    exact O.mul_nonneg _ _ hB1 (gks1' K O h1 L (dbl K s P) (zadd nA nB) (len_zadd L nA nB hA hB)
      (dbl_nn K O h1 s L P hP))
  have := O.add_le_add _ _ _ _ (O.le_refl (sumK K (fun c => sumK K (fun s => K.mul (K.mul (mono K nA c)
      (mono K nB (zx s (notL c)))) (K.mul (prodQ' K P c) (prodQ' K P (zx s (notL c))))) (bools L)) (bools L))) hZ
  rw [DetChain.add_zero'] at this
  exact this
where
  Sym2Local'.mul_neg (K : DetChain.CRing R) (x y : R) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
    rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]
  zero_le_sum' (K : DetChain.CRing R) (O : ORing K) {A : Type} (f : A → R) : ∀ l : List A,
      (∀ a, memL a l → O.le K.zero (f a)) → O.le K.zero (sumK K f l)
    | [], _ => O.le_refl _
    | a :: l, h => by
      have := O.add_le_add _ _ _ _ (h a (Or.inl rfl)) (zero_le_sum' K O f l (fun b hb => h b (Or.inr hb)))
      rw [K.zero_add] at this; exact this

/-- Double sums of products split: `Σ_c Σ_c' f(c) g(c') = (Σ f)(Σ g)`. -/
theorem dsum (f g : List Bool → R) (l : List (List Bool)) :
    sumK K (fun c => sumK K (fun c' => K.mul (f c) (g c')) l) l = K.mul (sumK K f l) (sumK K g l) :=
  BridgeChain.double_sum K f g l l

/-- **Monotonicity in the lattice.** Switching on one more plaquette `q` with weight `a + b U_q` (`b ≥ 0`) does not
    decrease any Wilson loop: `⟨W⟩_P ≤ ⟨W⟩_(P+q)`, cross-multiplied:
    `(Σ W w)(Σ w (a + b U_q)) ≤ (Σ W w (a + b U_q))(Σ w)`. -/
theorem monotone_plaquette (h1 : O.le K.zero K.one) (L : Nat) (P : List (List Nat × R × R))
    (hP : ∀ t, memL t P → t.1.length = L ∧ O.le K.zero t.2.2 ∧ O.le t.2.2 t.2.1)
    (nW q : List Nat) (hW : nW.length = L) (hq : q.length = L) (a b : R) (hb : O.le K.zero b) :
    O.le (K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L))
            (sumK K (fun c => K.mul (prodQ' K P c) (K.add a (K.mul b (mono K q c)))) (bools L)))
         (K.mul (sumK K (fun c => K.mul (K.mul (mono K nW c) (prodQ' K P c)) (K.add a (K.mul b (mono K q c)))) (bools L))
            (sumK K (prodQ' K P) (bools L))) := by
  -- GKS II with A = W, B = U_q
  have g := gks2 K O h1 L P hP nW q hW hq
  -- rewrite both double sums as products of single sums
  have eY : sumK K (fun c => sumK K (fun c' => K.mul (K.mul (mono K nW c) (mono K q c'))
      (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)) (bools L)
      = K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L))
          (sumK K (fun c => K.mul (mono K q c) (prodQ' K P c)) (bools L)) := by
    rw [← dsum]
    exact sumK_ext K _ _ (fun c => sumK_ext K _ _ (fun c' => mul_mid4 K _ _ _ _) _) _
  have eX : sumK K (fun c => sumK K (fun c' => K.mul (K.mul (mono K nW c) (mono K q c))
      (K.mul (prodQ' K P c) (prodQ' K P c'))) (bools L)) (bools L)
      = K.mul (sumK K (fun c => K.mul (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c)) (bools L))
          (sumK K (prodQ' K P) (bools L)) := by
    rw [← dsum]
    exact sumK_ext K _ _ (fun c => sumK_ext K _ _ (fun c' => by
      rw [K.mul_assoc (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c) (prodQ' K P c'), K.mul_assoc (mono K nW c) (mono K q c)]) _) _
  rw [eY, eX] at g
  -- expand both sides: the a-parts agree, the b-parts are b·Y ≤ b·X
  have hb' := O.mul_le_mul_right _ _ b g hb
  -- the two single sums with the new plaquette
  have hS1 : sumK K (fun c => K.mul (prodQ' K P c) (K.add a (K.mul b (mono K q c)))) (bools L)
      = K.add (K.mul a (sumK K (prodQ' K P) (bools L))) (K.mul b (sumK K (fun c => K.mul (mono K q c) (prodQ' K P c)) (bools L))) := by
    rw [mul_sumK, mul_sumK, ← sumK_add]
    exact sumK_ext K _ _ (fun c => by
      show K.mul (prodQ' K P c) (K.add a (K.mul b (mono K q c))) = K.add (K.mul a (prodQ' K P c)) (K.mul b (K.mul (mono K q c) (prodQ' K P c)))
      rw [K.distrib, K.mul_comm (prodQ' K P c) a, K.mul_comm (prodQ' K P c) (K.mul b (mono K q c)), K.mul_assoc]) _
  have hS2 : sumK K (fun c => K.mul (K.mul (mono K nW c) (prodQ' K P c)) (K.add a (K.mul b (mono K q c)))) (bools L)
      = K.add (K.mul a (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L)))
          (K.mul b (sumK K (fun c => K.mul (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c)) (bools L))) := by
    rw [mul_sumK, mul_sumK, ← sumK_add]
    exact sumK_ext K _ _ (fun c => by
      show K.mul (K.mul (mono K nW c) (prodQ' K P c)) (K.add a (K.mul b (mono K q c)))
        = K.add (K.mul a (K.mul (mono K nW c) (prodQ' K P c))) (K.mul b (K.mul (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c)))
      rw [K.distrib, K.mul_comm (K.mul (mono K nW c) (prodQ' K P c)) a]
      congr 1
      rw [K.mul_comm (K.mul (mono K nW c) (prodQ' K P c)) (K.mul b (mono K q c)), K.mul_assoc b, ← K.mul_assoc (mono K q c),
        K.mul_comm (mono K q c) (mono K nW c), K.mul_assoc (mono K nW c) (mono K q c), ← K.mul_assoc (mono K nW c)]) _
  rw [hS1, hS2, K.distrib, DetChain.right_distrib]
  -- (ΣWw)(aΣw) = (aΣWw)(Σw);  (ΣWw)(bΣUw) = (ΣWw ΣUw) b;  (bΣWUw)(Σw) = (ΣWUw Σw) b
  have e1 : K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L)) (K.mul a (sumK K (prodQ' K P) (bools L)))
      = K.mul (K.mul a (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L))) (sumK K (prodQ' K P) (bools L)) := by
    rw [swap3 K, ← K.mul_assoc]
  have e2 : K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L))
      (K.mul b (sumK K (fun c => K.mul (mono K q c) (prodQ' K P c)) (bools L)))
      = K.mul (K.mul (sumK K (fun c => K.mul (mono K nW c) (prodQ' K P c)) (bools L))
          (sumK K (fun c => K.mul (mono K q c) (prodQ' K P c)) (bools L))) b := by
    rw [swap3 K, K.mul_comm b]
  have e3 : K.mul (K.mul b (sumK K (fun c => K.mul (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c)) (bools L)))
      (sumK K (prodQ' K P) (bools L))
      = K.mul (K.mul (sumK K (fun c => K.mul (K.mul (mono K nW c) (mono K q c)) (prodQ' K P c)) (bools L))
          (sumK K (prodQ' K P) (bools L))) b := by
    rw [K.mul_assoc, K.mul_comm b]
  rw [e1, e2, e3]
  exact O.add_le_add _ _ _ _ (O.le_refl _) hb'

end GKS2

#print axioms GKS2.sgn_bx
#print axioms GKS2.pwR_mul
#print axioms GKS2.mono_zx
#print axioms GKS2.sgn_sq
#print axioms GKS2.mono_sq
#print axioms GKS2.mono_pm
#print axioms GKS2.prodQ'_double
#print axioms GKS2.nn_add
#print axioms GKS2.dbl_nn
#print axioms GKS2.gks2
#print axioms GKS2.dsum
#print axioms GKS2.monotone_plaquette
