/-
  lib/QMono.lean — T46 shared library (G1594): monomials and the Horner decomposition in R[x]/(G)
  (LibMonicQuot.qR, any monic G of degree r = N + 1 ≥ 2).

    coeff_qadd     coefficients of a sum
    mono_mulQ      a t^j · b t^k = ab t^(j+k)   (j + k ≤ N)
    tpowQ          t^n = mono n 1 (n ≤ N)
    mono0_add / mono0_mul / emb_pwQ / castN_q   R → qR, a ↦ a·1 is a ring map
    mul_t          t · X = shift of X when deg X < N
    clL f i n      the list [f i, f (i+1), …] of constants (length n)
    ev_cl          ev (clL f 0 (N + 1)) t = build N f        (Horner form)
    decompQ        A = ev (constant coefficients of A) t
    frob_charQ     characteristic p ⇒ (x + y)^(p^e) = x^(p^e) + y^(p^e) in qR
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MonicQuot
import lib.KumFrob

namespace LibQMono
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot

variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

theorem coeff_qadd (A B : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((qR K N g hg).add A B) k = K.add (coeff K N A k) (coeff K N B k) := coeff_build K N _ k hk

theorem supp_m {k : Nat} (a : R) (hk : k ≤ N) : Supp K (shN K k (dl K a)) (N + 1) :=
  fun _ hi => shN_far K a hk hi

theorem cv_m {j k : Nat} (a b : R) (hj : j ≤ N) (hk : k ≤ N) (n : Nat) :
    cv K (coeff K N (mono K N j a)) (coeff K N (mono K N k b)) n = shN K (j + k) (dl K (K.mul a b)) n := by
  rw [cv_ext K n _ (shN K j (dl K a)) _ (shN K k (dl K b)) (coeff_mono K a hj) (coeff_mono K b hk), cvM]

/-- **Monomial product.** -/
theorem mono_mulQ {j k : Nat} (a b : R) (hjk : j + k ≤ N) :
    (qR K N g hg).mul (mono K N j a) (mono K N k b) = mono K N (j + k) (K.mul a b) :=
  mul_char K N g hg _ _ (supp_m K N _ hjk)
    (cong_pt K _ _ (cv_m K N a b (Nat.le_trans (Nat.le_add_right j k) hjk) (Nat.le_trans (Nat.le_add_left k j) hjk)))

theorem tpowQ (hN : 1 ≤ N) : ∀ n, n ≤ N → pw (qR K N g hg) (tt K N) n = mono K N n K.one
  | 0, _ => rfl
  | n + 1, hn => by
    show (qR K N g hg).mul (pw (qR K N g hg) (tt K N) n) (mono K N 1 K.one) = mono K N (n + 1) K.one
    rw [tpowQ hN n (Nat.le_of_succ_le hn), mono_mulQ K N g hg _ _ hn]
    exact mono_congr K N _ (K.one_mul K.one)

theorem mono0_mul (a b : R) : (qR K N g hg).mul (mono K N 0 a) (mono K N 0 b) = mono K N 0 (K.mul a b) :=
  mono_mulQ K N g hg (j := 0) (k := 0) a b (Nat.zero_le N)

theorem mono0_add (a b : R) : (qR K N g hg).add (mono K N 0 a) (mono K N 0 b) = mono K N 0 (K.add a b) :=
  build_ext N _ _ (fun k hk => by
    show K.add (coeff K N (mono K N 0 a) k) (coeff K N (mono K N 0 b) k) = _
    rw [coeff_mono K a (Nat.zero_le N) k, coeff_mono K b (Nat.zero_le N) k]
    cases k with
    | zero => rfl
    | succ k => show K.add K.zero K.zero = K.zero; lib_ring)

theorem emb_pwQ (a : R) : ∀ n, pw (qR K N g hg) (mono K N 0 a) n = mono K N 0 (pw K a n)
  | 0 => rfl
  | n + 1 => by
    show (qR K N g hg).mul (pw (qR K N g hg) (mono K N 0 a) n) (mono K N 0 a) = mono K N 0 (K.mul (pw K a n) a)
    rw [emb_pwQ a n]; exact mono0_mul K N g hg _ _

theorem castN_q : ∀ n, castN (qR K N g hg) n = mono K N 0 (castN K n)
  | 0 => build_ext N _ _ (fun k _ => by
      cases k with
      | zero => rfl
      | succ k => rfl)
  | n + 1 => by
    show (qR K N g hg).add (qR K N g hg).one (castN (qR K N g hg) n) = mono K N 0 (K.add K.one (castN K n))
    rw [castN_q n]; exact mono0_add K N g hg _ _

/-- **Characteristic p.** (x + y)^(p^e) = x^(p^e) + y^(p^e). -/
theorem frob_charQ (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero) :
    ∀ e (x y : TP R N), pw (qR K N g hg) ((qR K N g hg).add x y) ((p1 + 1) ^ e)
      = (qR K N g hg).add (pw (qR K N g hg) x ((p1 + 1) ^ e)) (pw (qR K N g hg) y ((p1 + 1) ^ e)) := by
  have hc' : castN (qR K N g hg) (p1 + 1) = (qR K N g hg).zero := by
    rw [castN_q, hc]
    exact build_ext N _ _ (fun k _ => by
      cases k with
      | zero => rfl
      | succ k => rfl)
  intro e
  induction e with
  | zero =>
    intro x y
    show (qR K N g hg).mul (qR K N g hg).one ((qR K N g hg).add x y)
      = (qR K N g hg).add ((qR K N g hg).mul (qR K N g hg).one x) ((qR K N g hg).mul (qR K N g hg).one y)
    lib_ring
  | succ e ih =>
    intro x y
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl]
    rw [LibEuler.pw_mul_r, LibEuler.pw_mul_r, LibEuler.pw_mul_r, ih, LibFrob.frob_add (qR K N g hg) p1 hp hc']

/-- **Multiplication by t is a shift** (deg X < N). -/
theorem mul_t (hN : 1 ≤ N) (X : TP R N) (hX : Supp K (coeff K N X) N) :
    (qR K N g hg).mul (tt K N) X = build N (sh K (coeff K N X)) := by
  have hs : Supp K (sh K (coeff K N X)) (N + 1) := fun i hi =>
    match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero N)
    | i + 1, hi => hX i (Nat.le_of_succ_le_succ hi)
  refine mul_char K N g hg _ _ hs (cong_pt K _ _ (fun n => ?_))
  show cv K (coeff K N (mono K N 1 K.one)) (coeff K N X) n = sh K (coeff K N X) n
  rw [cv_ext K n _ (shN K 1 (dl K K.one)) _ (coeff K N X) (coeff_mono K K.one hN) (fun _ => rfl), cv_shN]
  cases n with
  | zero => rfl
  | succ n =>
    show cv K (dl K K.one) (coeff K N X) n = coeff K N X n
    rw [cv_comm, cv_dl_r]; generalize coeff K N X n = a; lib_ring

/-- constants f i, f (i+1), …, f (i+n−1) -/
def clL (f : Nat → R) : Nat → Nat → List (TP R N)
  | _, 0 => []
  | i, n + 1 => mono K N 0 (f i) :: clL f (i + 1) n

/-- coefficients of ev (clL f i n) t -/
def tf (f : Nat → R) : Nat → Nat → Nat → R
  | _, 0 => fun _ => K.zero
  | i, n + 1 => fun k => K.add (dl K (f i) k) (sh K (tf f (i + 1) n) k)

theorem tf_supp (f : Nat → R) : ∀ (i n : Nat), Supp K (tf K f i n) n
  | _, 0 => fun _ _ => rfl
  | i, n + 1 => fun k hk =>
    match k, hk with
    | 0, hk => absurd hk (Nat.not_succ_le_zero n)
    | k + 1, hk => by
      show K.add K.zero (tf K f (i + 1) n k) = K.zero
      rw [tf_supp f (i + 1) n k (Nat.le_of_succ_le_succ hk)]; lib_ring

theorem tf_val (f : Nat → R) : ∀ (i n k : Nat), k < n → tf K f i n k = f (i + k)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | i, _ + 1, 0, _ => by show K.add (f i) K.zero = f (i + 0); generalize f i = a; lib_ring
  | i, n + 1, k + 1, h => by
    show K.add K.zero (tf K f (i + 1) n k) = f (i + (k + 1))
    rw [tf_val f (i + 1) n k (Nat.lt_of_succ_lt_succ h), show i + 1 + k = i + (k + 1) by lib_nat]
    generalize f (i + (k + 1)) = a; lib_ring

theorem ev_clL (hN : 1 ≤ N) (f : Nat → R) : ∀ (i n : Nat), n ≤ N + 1 →
    LibPoly.ev (qR K N g hg) (clL K N f i n) (tt K N) = build N (tf K f i n)
  | _, 0, _ => rfl
  | i, n + 1, hn => by
    show (qR K N g hg).add (mono K N 0 (f i)) ((qR K N g hg).mul (tt K N) (LibPoly.ev (qR K N g hg) (clL K N f (i + 1) n) (tt K N)))
      = build N (tf K f i (n + 1))
    have hnN : n ≤ N := Nat.le_of_succ_le_succ hn
    have hb := coeff_build_s K N (supp_mono K (tf_supp K f (i + 1) n) (Nat.le_succ_of_le hnN))
    rw [ev_clL hN f (i + 1) n (Nat.le_succ_of_le hnN),
      mul_t K N g hg hN _ (fun k hk => by rw [hb k]; exact tf_supp K f (i + 1) n k (Nat.le_trans hnN hk))]
    refine build_ext N _ _ (fun k hk => ?_)
    show K.add (coeff K N (mono K N 0 (f i)) k) (coeff K N (build N (sh K (coeff K N (build N (tf K f (i + 1) n))))) k)
      = K.add (dl K (f i) k) (sh K (tf K f (i + 1) n) k)
    rw [coeff_mono K _ (Nat.zero_le N) k, coeff_build K N _ k hk]
    cases k with
    | zero => rfl
    | succ k => show K.add K.zero (coeff K N (build N (tf K f (i + 1) n)) k) = K.add K.zero (tf K f (i + 1) n k); rw [hb k]

/-- **Horner form.** ev [f 0, …, f N] t = build N f. -/
theorem ev_cl (hN : 1 ≤ N) (f : Nat → R) : LibPoly.ev (qR K N g hg) (clL K N f 0 (N + 1)) (tt K N) = build N f := by
  rw [ev_clL K N g hg hN f 0 (N + 1) (Nat.le_refl _)]
  exact build_ext N _ _ (fun k hk => by rw [tf_val K f 0 (N + 1) k (Nat.lt_succ_of_le hk), Nat.zero_add])

/-- **Decomposition.** A = Σ (coeff A k)·t^k. -/
theorem decompQ (hN : 1 ≤ N) (A : TP R N) : LibPoly.ev (qR K N g hg) (clL K N (coeff K N A) 0 (N + 1)) (tt K N) = A :=
  (ev_cl K N g hg hN _).trans (build_coeff K N A)

end LibQMono

#print axioms LibQMono.mono_mulQ
#print axioms LibQMono.tpowQ
#print axioms LibQMono.castN_q
#print axioms LibQMono.emb_pwQ
#print axioms LibQMono.frob_charQ
#print axioms LibQMono.mul_t
#print axioms LibQMono.ev_cl
#print axioms LibQMono.decompQ

#print axioms LibQMono.coeff_qadd
#print axioms LibQMono.supp_m
#print axioms LibQMono.cv_m
#print axioms LibQMono.mono0_mul
#print axioms LibQMono.mono0_add
#print axioms LibQMono.tf_supp
#print axioms LibQMono.tf_val
#print axioms LibQMono.ev_clL
