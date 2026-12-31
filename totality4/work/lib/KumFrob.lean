/-
  lib/KumFrob.lean — T46 shared library (G1566): monomials and the Frobenius of R[x]/(x^r − c) (LibKumRing, r = N + 1).

    mono N k a      a·t^k  (coefficients shN k (dl a))
    cvM             (a t^j) ∗ (b t^k) = ab t^(j+k)  as coefficient sequences
    mono_mul        j + k ≤ N ⇒ a t^j · b t^k = ab t^(j+k)
    mono_wrap       j + k = s + r ⇒ a t^j · b t^k = c·ab t^s
    decomp          A = Σ_{k ≤ N} (coeff A k) t^k        (partial sums S n A)
    tpow, t_r       t^k = mono k 1 (k ≤ N),  t^r = c
    castN_kum       castN (kumR) n = mono 0 (castN n)
    frob_coeff      if x ↦ x^Q is additive on kumR, a^Q = a on R and Q = 1 + r·m, then for k ≤ N
                    coeff (A^Q) k = w^k · coeff A k,   w = c^m
    frob_char       the additivity hypothesis from characteristic p and Q = p^e (LibFrob.frob_add)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumRing
import lib.Frob

namespace LibKumFrob
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing

variable {R : Type} (K : CRing R)

def mono (N k : Nat) (a : R) : TP R N := build N (shN K k (dl K a))

theorem shN_shift : ∀ (r s : Nat) (f : Nat → R) (m : Nat), shN K (s + r) f (m + r) = shN K s f m
  | 0, _, _, _ => rfl
  | r + 1, s, f, m => shN_shift r s f m

theorem cvM (j k : Nat) (a b : R) (i : Nat) :
    cv K (shN K j (dl K a)) (shN K k (dl K b)) i = shN K (j + k) (dl K (K.mul a b)) i := by
  cases Nat.lt_or_ge i j with
  | inl h => rw [cv_shN_lo K j _ _ i h, shN_lo K (j + k) _ i (Nat.lt_of_lt_of_le h (Nat.le_add_right j k))]
  | inr h =>
    obtain ⟨i1, hi1⟩ := le_split j i h
    rw [hi1, cv_shN_hi K j, cv_comm]
    cases Nat.lt_or_ge i1 k with
    | inl h2 =>
      rw [cv_shN_lo K k _ _ i1 h2, shN_lo K (j + k) _ (i1 + j) (by rw [Nat.add_comm j k]; exact Nat.add_lt_add_right h2 j)]
    | inr h2 =>
      obtain ⟨i2, hi2⟩ := le_split k i1 h2
      rw [hi2, cv_shN_hi K k, cv_dl_r, show i2 + k + j = i2 + (j + k) by lib_nat, shN_hi]
      cases i2 with
      | zero => show K.mul b a = K.mul a b; lib_ring
      | succ _ => show K.mul K.zero a = K.zero; lib_ring

theorem shN_far {N k i : Nat} (a : R) (hk : k ≤ N) (hi : N < i) : shN K k (dl K a) i = K.zero := by
  obtain ⟨d, hd⟩ := le_split k i (Nat.le_trans hk (Nat.le_of_lt hi))
  rw [hd, shN_hi]
  cases d with
  | zero => rw [hd, Nat.zero_add] at hi; exact absurd (Nat.lt_of_lt_of_le hi hk) (Nat.lt_irrefl N)
  | succ _ => rfl

theorem coeff_all (N : Nat) (f : Nat → R) (hf : ∀ i, N < i → f i = K.zero) (i : Nat) : coeff K N (build N f) i = f i := by
  cases Nat.lt_or_ge N i with
  | inl hi => rw [coeff_zero K N _ i hi, hf i hi]
  | inr hi => exact coeff_build K N f i hi

theorem coeff_mono {N k : Nat} (a : R) (hk : k ≤ N) (i : Nat) : coeff K N (mono K N k a) i = shN K k (dl K a) i :=
  coeff_all K N _ (fun _ hi => shN_far K a hk hi) i

theorem kmul_coeffs (N : Nat) (c : R) {j k : Nat} (a b : R) (hj : j ≤ N) (hk : k ≤ N) (m : Nat) (hm : m ≤ N) :
    coeff K N ((kumR K N c).mul (mono K N j a) (mono K N k b)) m
      = K.add (shN K (j + k) (dl K (K.mul a b)) m) (K.mul c (shN K (j + k) (dl K (K.mul a b)) (m + (N + 1)))) := by
  rw [coeff_kmul K N c _ _ m hm]
  have e : ∀ n, cv K (coeff K N (mono K N j a)) (coeff K N (mono K N k b)) n = shN K (j + k) (dl K (K.mul a b)) n := fun n => by
    rw [cv_ext K n _ (shN K j (dl K a)) _ (shN K k (dl K b)) (coeff_mono K a hj) (coeff_mono K b hk), cvM]
  rw [e, e]

/-- **Monomial product.** -/
theorem mono_mul (N : Nat) (c : R) {j k : Nat} (a b : R) (hjk : j + k ≤ N) :
    (kumR K N c).mul (mono K N j a) (mono K N k b) = mono K N (j + k) (K.mul a b) := by
  have hj : j ≤ N := Nat.le_trans (Nat.le_add_right j k) hjk
  have hk : k ≤ N := Nat.le_trans (Nat.le_add_left k j) hjk
  refine tp_ext K N _ _ (fun m hm => ?_)
  rw [kmul_coeffs K N c a b hj hk m hm, coeff_mono K _ hjk m,
    shN_far K _ hjk (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_left (N + 1) m))]
  lib_ring

theorem s_le {N j k s : Nat} (hj : j ≤ N) (hk : k ≤ N) (hs : j + k = s + (N + 1)) : s ≤ N := by
  cases Nat.lt_or_ge N s with
  | inl h =>
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add h (Nat.lt_succ_self N)) (hs ▸ Nat.add_le_add hj hk)) (Nat.lt_irrefl _)
  | inr h => exact h

theorem shN_dl_smul (s : Nat) (c x : R) (m : Nat) : shN K s (dl K (K.mul c x)) m = K.mul c (shN K s (dl K x) m) := by
  cases Nat.lt_or_ge m s with
  | inl h => rw [shN_lo K s _ m h, shN_lo K s _ m h]; lib_ring
  | inr h =>
    obtain ⟨d, hd⟩ := le_split s m h
    rw [hd, shN_hi, shN_hi]
    cases d with
    | zero => rfl
    | succ d => show K.zero = K.mul c K.zero; lib_ring

/-- **Wrap-around.** j + k = s + r ⇒ a t^j · b t^k = c·ab t^s. -/
theorem mono_wrap (N : Nat) (c : R) {j k s : Nat} (a b : R) (hj : j ≤ N) (hk : k ≤ N) (hs : j + k = s + (N + 1)) :
    (kumR K N c).mul (mono K N j a) (mono K N k b) = mono K N s (K.mul c (K.mul a b)) := by
  have hsN := s_le hj hk hs
  refine tp_ext K N _ _ (fun m hm => ?_)
  rw [kmul_coeffs K N c a b hj hk m hm, coeff_mono K _ hsN m, hs,
    shN_lo K _ _ m (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hm) (Nat.le_add_left (N + 1) s)), shN_shift, shN_dl_smul K s c (K.mul a b) m]
  lib_ring

/-! ### Decomposition into monomials -/

def S (N : Nat) (c : R) (A : TP R N) : Nat → TP R N
  | 0 => (kumR K N c).zero
  | n + 1 => (kumR K N c).add (S N c A n) (mono K N n (coeff K N A n))

theorem S_coeff (N : Nat) (c : R) (A : TP R N) : ∀ n, n ≤ N + 1 → ∀ i, i ≤ N →
    (i < n → coeff K N (S K N c A n) i = coeff K N A i) ∧ (n ≤ i → coeff K N (S K N c A n) i = K.zero)
  | 0, _, i, hi => ⟨fun h => absurd h (Nat.not_lt_zero i), fun _ => coeff_build K N _ i hi⟩
  | n + 1, hn, i, hi => by
    have hnN : n ≤ N := Nat.le_of_succ_le_succ hn
    have ih := S_coeff N c A n (Nat.le_of_succ_le hn) i hi
    have e : coeff K N (S K N c A (n + 1)) i = K.add (coeff K N (S K N c A n) i) (shN K n (dl K (coeff K N A n)) i) := by
      show coeff K N ((kumR K N c).add _ _) i = _
      rw [coeff_kadd K N c _ _ i hi, coeff_mono K _ hnN i]
    rw [e]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases Nat.lt_or_ge i n with
      | inl h' => rw [ih.1 h', shN_lo K n _ i h']; lib_ring
      | inr h' =>
        have ein : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
        rw [ih.2 h', ein]
        have t := shN_hi K n (dl K (coeff K N A n)) 0
        rw [Nat.zero_add] at t
        rw [t]; show K.add K.zero (coeff K N A n) = coeff K N A n; lib_ring
    · rw [ih.2 (Nat.le_of_succ_le h)]
      obtain ⟨d, hd⟩ := le_split n i (Nat.le_of_succ_le h)
      rw [hd, shN_hi]
      cases d with
      | zero => rw [hd, Nat.zero_add] at h; exact absurd h (Nat.lt_irrefl n)
      | succ d => show K.add K.zero K.zero = K.zero; lib_ring

/-- **Decomposition.** A = Σ_{k ≤ N} (coeff A k)·t^k. -/
theorem decomp (N : Nat) (c : R) (A : TP R N) : S K N c A (N + 1) = A :=
  tp_ext K N _ _ (fun i hi => (S_coeff K N c A (N + 1) (Nat.le_refl _) i hi).1 (Nat.lt_succ_of_le hi))

/-! ### Powers -/

def tt (N : Nat) : TP R N := mono K N 1 K.one

theorem emb_pw (N : Nat) (c a : R) : ∀ n, pw (kumR K N c) (mono K N 0 a) n = mono K N 0 (pw K a n)
  | 0 => rfl
  | n + 1 => by
    show (kumR K N c).mul (pw (kumR K N c) (mono K N 0 a) n) (mono K N 0 a) = mono K N 0 (K.mul (pw K a n) a)
    rw [emb_pw N c a n]; exact mono_mul K N c (j := 0) (k := 0) _ _ (Nat.zero_le N)

theorem mono_congr (N k : Nat) {a b : R} (h : a = b) : mono K N k a = mono K N k b := by rw [h]

theorem tpow (N : Nat) (c : R) (hN : 1 ≤ N) : ∀ n, n ≤ N → pw (kumR K N c) (tt K N) n = mono K N n K.one
  | 0, _ => rfl
  | n + 1, hn => by
    show (kumR K N c).mul (pw (kumR K N c) (tt K N) n) (mono K N 1 K.one) = mono K N (n + 1) K.one
    rw [tpow N c hN n (Nat.le_of_succ_le hn), mono_mul K N c _ _ hn]
    exact mono_congr K N _ (K.one_mul K.one)

theorem t_r (N : Nat) (c : R) (hN : 1 ≤ N) : pw (kumR K N c) (tt K N) (N + 1) = mono K N 0 c := by
  show (kumR K N c).mul (pw (kumR K N c) (tt K N) N) (mono K N 1 K.one) = mono K N 0 c
  rw [tpow K N c hN N (Nat.le_refl N), mono_wrap K N c (s := 0) _ _ (Nat.le_refl N) hN (by rw [Nat.zero_add])]
  exact mono_congr K N _ (by lib_ring)

theorem mono_scal (N : Nat) (c b a : R) {k : Nat} (hk : k ≤ N) :
    (kumR K N c).mul (mono K N 0 b) (mono K N k a) = mono K N k (K.mul b a) := by
  have t := mono_mul K N c (j := 0) (k := k) b a (by rw [Nat.zero_add]; exact hk)
  rw [Nat.zero_add] at t; exact t

theorem castN_kum (N : Nat) (c : R) : ∀ n, castN (kumR K N c) n = mono K N 0 (castN K n)
  | 0 => build_ext N _ _ (fun k _ => by
      cases k with
      | zero => rfl
      | succ k => rfl)
  | n + 1 => by
    show (kumR K N c).add (kumR K N c).one (castN (kumR K N c) n) = mono K N 0 (K.add K.one (castN K n))
    rw [castN_kum N c n]
    refine build_ext N _ _ (fun k hk => ?_)
    show K.add (coeff K N (build N (dl K K.one)) k) (coeff K N (build N (dl K (castN K n))) k) = dl K (K.add K.one (castN K n)) k
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]
    cases k with
    | zero => rfl
    | succ k => show K.add K.zero K.zero = K.zero; lib_ring

section Frob
variable (N : Nat) (c : R) (hN : 1 ≤ N) (Q m : Nat) (hQ : Q = 1 + (N + 1) * m)
  (hadd : ∀ x y : TP R N, pw (kumR K N c) ((kumR K N c).add x y) Q = (kumR K N c).add (pw (kumR K N c) x Q) (pw (kumR K N c) y Q))
  (hF : ∀ a : R, pw K a Q = a)

include hN hQ in
theorem t_Q : pw (kumR K N c) (tt K N) Q = (kumR K N c).mul (mono K N 0 (pw K c m)) (tt K N) := by
  rw [hQ, LibEuler.pw_add_r, LibEuler.pw_mul_r, t_r K N c hN, emb_pw]
  show (kumR K N c).mul ((kumR K N c).mul (kumR K N c).one (tt K N)) _ = _
  rw [(kumR K N c).one_mul, (kumR K N c).mul_comm]

include hN hQ hF in
theorem mono_frob {k : Nat} (hk : k ≤ N) (a : R) :
    pw (kumR K N c) (mono K N k a) Q = mono K N k (K.mul (pw K (pw K c m) k) a) := by
  have e1 : mono K N k a = (kumR K N c).mul (mono K N 0 a) (pw (kumR K N c) (tt K N) k) := by
    rw [tpow K N c hN k hk, mono_scal K N c _ _ hk]; exact mono_congr K N _ (by lib_ring)
  rw [e1, LibEuler.mul_pw_r, emb_pw, hF, ← LibEuler.pw_mul_r, Nat.mul_comm k Q, LibEuler.pw_mul_r, t_Q K N c hN Q m hQ,
    LibEuler.mul_pw_r, emb_pw, tpow K N c hN k hk, mono_scal K N c _ _ hk, mono_scal K N c _ _ hk]
  exact mono_congr K N _ (by lib_ring)

include hQ in
theorem pw_zero_Q : pw (kumR K N c) (kumR K N c).zero Q = (kumR K N c).zero := by
  rw [hQ, Nat.add_comm]
  show (kumR K N c).mul (pw (kumR K N c) (kumR K N c).zero ((N + 1) * m)) (kumR K N c).zero = (kumR K N c).zero
  generalize pw (kumR K N c) (kumR K N c).zero ((N + 1) * m) = x
  lib_ring

include hN hQ hadd hF in
theorem S_frob (A : TP R N) : ∀ n, n ≤ N + 1 →
    pw (kumR K N c) (S K N c A n) Q = S K N c (build N (fun k => K.mul (pw K (pw K c m) k) (coeff K N A k))) n
  | 0, _ => pw_zero_Q K N c Q m hQ
  | n + 1, hn => by
    have hnN : n ≤ N := Nat.le_of_succ_le_succ hn
    show pw (kumR K N c) ((kumR K N c).add _ _) Q = (kumR K N c).add _ _
    rw [hadd, S_frob A n (Nat.le_of_succ_le hn), mono_frob K N c hN Q m hQ hF hnN, coeff_build K N _ n hnN]

include hN hQ hadd hF in
/-- **Frobenius on R[x]/(x^r − c).** coeff (A^Q) k = (c^m)^k · coeff A k for k ≤ N. -/
theorem frob_coeff (A : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N (pw (kumR K N c) A Q) k = K.mul (pw K (pw K c m) k) (coeff K N A k) := by
  have e := S_frob K N c hN Q m hQ hadd hF A (N + 1) (Nat.le_refl _)
  rw [decomp, decomp] at e
  rw [e, coeff_build K N _ k hk]

end Frob

/-- **Additivity of x ↦ x^(p^e)** on kumR from characteristic p. -/
theorem frob_char (N : Nat) (c : R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero) :
    ∀ e (x y : TP R N), pw (kumR K N c) ((kumR K N c).add x y) ((p1 + 1) ^ e)
      = (kumR K N c).add (pw (kumR K N c) x ((p1 + 1) ^ e)) (pw (kumR K N c) y ((p1 + 1) ^ e)) := by
  have hc' : castN (kumR K N c) (p1 + 1) = (kumR K N c).zero := by
    rw [castN_kum, hc]
    exact build_ext N _ _ (fun k _ => by
      cases k with
      | zero => rfl
      | succ k => rfl)
  intro e
  induction e with
  | zero =>
    intro x y
    show (kumR K N c).mul (kumR K N c).one ((kumR K N c).add x y)
      = (kumR K N c).add ((kumR K N c).mul (kumR K N c).one x) ((kumR K N c).mul (kumR K N c).one y)
    lib_ring
  | succ e ih =>
    intro x y
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl]
    rw [LibEuler.pw_mul_r, LibEuler.pw_mul_r, LibEuler.pw_mul_r, ih, LibFrob.frob_add (kumR K N c) p1 hp hc']

end LibKumFrob

#print axioms LibKumFrob.cvM
#print axioms LibKumFrob.mono_mul
#print axioms LibKumFrob.mono_wrap
#print axioms LibKumFrob.decomp
#print axioms LibKumFrob.t_r
#print axioms LibKumFrob.castN_kum
#print axioms LibKumFrob.frob_coeff
#print axioms LibKumFrob.frob_char

#print axioms LibKumFrob.shN_shift
#print axioms LibKumFrob.shN_far
#print axioms LibKumFrob.coeff_all
#print axioms LibKumFrob.coeff_mono
#print axioms LibKumFrob.kmul_coeffs
#print axioms LibKumFrob.s_le
#print axioms LibKumFrob.shN_dl_smul
#print axioms LibKumFrob.S_coeff
#print axioms LibKumFrob.emb_pw
#print axioms LibKumFrob.mono_congr
#print axioms LibKumFrob.tpow
#print axioms LibKumFrob.mono_scal
#print axioms LibKumFrob.t_Q
#print axioms LibKumFrob.mono_frob
#print axioms LibKumFrob.pw_zero_Q
#print axioms LibKumFrob.S_frob
