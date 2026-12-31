/-
  lib/acc/AccGTLayer.lean — T46 shared library, P vs NP cell 5' (round 1646, MixLB route (f2), step 2): one more
  layer of MOD_p gates (Grolmusz–Tardos Lemma 3.2, SIAM J. Comput. 29 (2000), p. 1213, done by hand). RepF k m N T t
  S F says: each of the gates F j (j < S) is, for every input, a mod-p sum (p = k + 1) of T terms, each a function
  of the residues mod m of t linear forms. RepU is the same for all j with one set of witnesses. layer_rep: then every MOD_p gate of the next layer (shift c u, wire
  multiplicities w u j over the S gates) is a mod-p sum of (T S + 1)^k + 1 terms over k t forms. The terms are
  read from the residue list chunk by chunk (takeN/dropN, take_resL, drop_resL): term ii multiplies the k lower
  terms named by the base-(T S + 1) digits of ii (digit 0 is the shift). Proof: Fermat (AccGTTop.fermat_ind),
  the power of a congruence (AccGTPowZ.pow_shift) and the digit expansion (AccGTPowZ.powZ_expand).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTTop
import lib.acc.AccGTPowZ
import lib.KronIdDet

namespace LibAccGTLayer
open LibMod LibAccGTClust LibAccGTGlue LibAccGTPowZ
open LibAccCoverB (sumN)
open LibAccBlkSum (blk_md blk_dv)
open LibDerange (ble_true ble_false)
open LibAccGTTop (fK fermat_ind dg)

/-- a family of S gates, each a mod-p sum of T terms over t forms. -/
def RepF (k m N T t S : Nat) (F : Nat → (Nat → Bool) → Bool) : Prop :=
  ∃ (g : Nat → Nat → List Nat → Int) (a : Nat → Nat → Nat → Nat) (K : Nat → (Nat → Bool) → Int),
    ∀ j, j < S → ∀ x, ((bv (F j x) : Nat) : Int) = sumG (g j) (a j) m N t x T + ((k + 1 : Nat) : Int) * K j x

/-- the same for all gates u (uniform witnesses). -/
def RepU (k m N T t : Nat) (F : Nat → (Nat → Bool) → Bool) : Prop :=
  ∃ (g : Nat → Nat → List Nat → Int) (a : Nat → Nat → Nat → Nat) (K : Nat → (Nat → Bool) → Int),
    ∀ j x, ((bv (F j x) : Nat) : Int) = sumG (g j) (a j) m N t x T + ((k + 1 : Nat) : Int) * K j x

theorem repU_repF (k m N T t S : Nat) (F : Nat → (Nat → Bool) → Bool) (h : RepU k m N T t F) : RepF k m N T t S F :=
  match h with
  | ⟨g, a, K, hg⟩ => ⟨g, a, K, fun j _ x => hg j x⟩

/-- the next layer: MOD_p gates with shifts c u and wire multiplicities w u j. -/
def layF (k S : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (u : Nat)
    (x : Nat → Bool) : Bool :=
  Nat.beq (md (k + 1) (c u + sumN (fun j => w u j * bv (F j x)) S)) 0

theorem sumG_sumZ (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m N t : Nat) (x : Nat → Bool) : ∀ M,
    sumG g a m N t x M = sumZ (fun i => g i (resL a m N t i x t)) M
  | 0 => rfl
  | M + 1 => by
    show sumG g a m N t x M + g M (resL a m N t M x t) = sumZ (fun i => g i (resL a m N t i x t)) M + g M (resL a m N t M x t)
    rw [sumG_sumZ g a m N t x M]

theorem sumZ_front (f : Nat → Int) : ∀ b, sumZ f (b + 1) = f 0 + sumZ (fun e => f (e + 1)) b
  | 0 => (show 0 + f 0 = f 0 + 0 by lib_int)
  | b + 1 => by
    show sumZ f (b + 1) + f (b + 1) = f 0 + (sumZ (fun e => f (e + 1)) b + f (b + 1))
    rw [sumZ_front f b]
    generalize sumZ (fun e => f (e + 1)) b = A
    generalize f 0 = B
    generalize f (b + 1) = C
    lib_int

theorem sumZ_lin (f g : Nat → Int) (P : Int) : ∀ M, sumZ (fun j => f j + P * g j) M = sumZ f M + P * sumZ g M
  | 0 => (show (0 : Int) = 0 + P * 0 by lib_int)
  | M + 1 => by
    show sumZ (fun j => f j + P * g j) M + (f M + P * g M) = sumZ f M + f M + P * (sumZ g M + g M)
    rw [sumZ_lin f g P M]
    generalize sumZ f M = A
    generalize sumZ g M = B
    generalize f M = C
    generalize g M = D
    lib_int

theorem sumN_cast (f : Nat → Nat) : ∀ M, ((sumN f M : Nat) : Int) = sumZ (fun j => ((f j : Nat) : Int)) M
  | 0 => rfl
  | M + 1 => by
    show ((sumN f M + f M : Nat) : Int) = sumZ (fun j => ((f j : Nat) : Int)) M + ((f M : Nat) : Int)
    rw [← sumN_cast f M]; rfl

theorem bv_cast (b : Bool) : ((bv b : Nat) : Int) = cond b 1 0 := by cases b <;> rfl

def takeN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | r + 1, h :: l => h :: takeN r l

def dropN : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | r + 1, _ :: l => dropN r l

theorem take_resL (a b : Nat → Nat → Nat) (m N t t' i i0 s : Nat) (x : Nat → Bool) : ∀ r,
    (∀ r', r' < r → a (i * t' + (s + r')) = b (i0 * t + r')) →
    takeN r (resL a m N t' i x (s + r)) = resL b m N t i0 x r
  | 0, _ => rfl
  | r + 1, h => by
    show md m (linF (a (i * t' + (s + r))) x N) :: takeN r (resL a m N t' i x (s + r)) =
      md m (linF (b (i0 * t + r)) x N) :: resL b m N t i0 x r
    rw [h r (Nat.lt_succ_self r), take_resL a b m N t t' i i0 s x r (fun r' hr' => h r' (Nat.lt_succ_of_lt hr'))]

theorem drop_resL (a : Nat → Nat → Nat) (m N t' i s : Nat) (x : Nat → Bool) : ∀ r,
    dropN r (resL a m N t' i x (s + r)) = resL a m N t' i x s
  | 0 => rfl
  | r + 1 => drop_resL a m N t' i s x r

def jOf (T d : Nat) : Nat := dv T (d - 1)
def iOf (T d : Nat) : Nat := md T (d - 1)

/-- the forms of the next layer. -/
def aL (n T t k : Nat) (a : Nat → Nat → Nat → Nat) (idx : Nat) : Nat → Nat :=
  cond (Nat.beq (dg n (dv (k * t) idx) (dv t (md (k * t) idx))) 0) (fun _ => 0)
    (a (jOf T (dg n (dv (k * t) idx) (dv t (md (k * t) idx))))
      (iOf T (dg n (dv (k * t) idx) (dv t (md (k * t) idx))) * t + md t (md (k * t) idx)))

theorem aL_eq (n T t k : Nat) (a : Nat → Nat → Nat → Nat) (ii q r : Nat) (hq : q < k) (hr : r < t) :
    aL n T t k a (ii * (k * t) + (q * t + r)) =
      cond (Nat.beq (dg n ii q) 0) (fun _ => 0) (a (jOf T (dg n ii q)) (iOf T (dg n ii q) * t + r)) := by
  have h1 : q * t + r < k * t := by
    have h0 := LibKronIdDet.lt_flat q r k t hq hr
    rw [Nat.mul_comm t k] at h0
    exact h0
  unfold aL
  rw [Nat.mul_comm ii (k * t), blk_md (k * t) ii _ h1, blk_dv (k * t) ii _ h1, Nat.mul_comm q t,
    blk_md t q r hr, blk_dv t q r hr]

/-- the value of digit d: the shift for d = 0, else w times the lower term (jOf, iOf). -/
def zval (T : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int) (d : Nat) (l : List Nat) : Int :=
  cond (Nat.beq d 0) c (w (jOf T d) * g (jOf T d) (iOf T d) l)

def zz (m N T t : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int) (a : Nat → Nat → Nat → Nat)
    (x : Nat → Bool) (d : Nat) : Int :=
  zval T c w g d (resL (a (jOf T d)) m N t (iOf T d) x t)

def rd (n T t : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int) (ii : Nat) : Nat → List Nat → Int
  | 0, _ => 1
  | q + 1, l => zval T c w g (dg n ii q) (takeN t l) * rd n T t c w g ii q (dropN t l)

def prodQZ (u : Nat → Int) (n i : Nat) : Nat → Int
  | 0 => 1
  | e + 1 => u (dg n i e) * prodQZ u n i e

theorem prodQZ_succ (u : Nat → Int) (n : Nat) : ∀ e i, prodQZ u n i (e + 1) = u (md n i) * prodQZ u n (dv n i) e
  | 0, i => (show u (md n i) * 1 = u (md n i) * 1 from rfl)
  | e + 1, i => by
    show u (dg n (dv n i) e) * prodQZ u n i (e + 1) = u (md n i) * (u (dg n (dv n i) e) * prodQZ u n (dv n i) e)
    rw [prodQZ_succ u n e i]
    generalize u (dg n (dv n i) e) = A
    generalize u (md n i) = B
    generalize prodQZ u n (dv n i) e = C
    lib_int

theorem prodQZ_eq (u : Nat → Int) (n : Nat) : ∀ e i, prodQZ u n i e = prodZ u n i e
  | 0, _ => rfl
  | e + 1, i => by
    rw [prodQZ_succ, prodQZ_eq u n e (dv n i)]; rfl

theorem rd_eq (n T t k m N : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int)
    (a : Nat → Nat → Nat → Nat) (x : Nat → Bool) (ii : Nat) : ∀ q, q ≤ k →
    rd n T t c w g ii q (resL (aL n T t k a) m N (k * t) ii x (q * t)) = prodQZ (zz m N T t c w g a x) n ii q
  | 0, _ => rfl
  | q + 1, hq => by
    rw [Nat.succ_mul]
    show zval T c w g (dg n ii q) (takeN t (resL (aL n T t k a) m N (k * t) ii x (q * t + t))) *
        rd n T t c w g ii q (dropN t (resL (aL n T t k a) m N (k * t) ii x (q * t + t))) =
      zz m N T t c w g a x (dg n ii q) * prodQZ (zz m N T t c w g a x) n ii q
    rw [drop_resL, rd_eq n T t k m N c w g a x ii q (Nat.le_of_succ_le hq)]
    have e : zval T c w g (dg n ii q) (takeN t (resL (aL n T t k a) m N (k * t) ii x (q * t + t))) =
        zz m N T t c w g a x (dg n ii q) := by
      unfold zz zval
      cases hb : Nat.beq (dg n ii q) 0 with
      | true => rfl
      | false =>
        show w (jOf T (dg n ii q)) * g (jOf T (dg n ii q)) (iOf T (dg n ii q))
            (takeN t (resL (aL n T t k a) m N (k * t) ii x (q * t + t))) =
          w (jOf T (dg n ii q)) * g (jOf T (dg n ii q)) (iOf T (dg n ii q))
            (resL (a (jOf T (dg n ii q))) m N t (iOf T (dg n ii q)) x t)
        rw [take_resL (aL n T t k a) (a (jOf T (dg n ii q))) m N t (k * t) ii (iOf T (dg n ii q)) (q * t) x t
          (fun r' hr' => by rw [aL_eq n T t k a ii q r' (Nat.lt_of_succ_le hq) hr', hb]; rfl)]
    rw [e]

/-- the shift digit plus the lower terms: the digit sum is the weighted sum of the lower gates' term sums. -/
theorem zz_sum (m N T t S : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int)
    (a : Nat → Nat → Nat → Nat) (x : Nat → Bool) :
    sumZ (zz m N T t c w g a x) (T * S + 1) = c + sumZ (fun j => w j * sumG (g j) (a j) m N t x T) S := by
  rw [sumZ_front, LibAccGTPowZ.sumZ_blocks]
  show c + _ = c + _
  refine congrArg (fun z => c + z) (sumZ_congr _ _ S (fun j _ => ?_))
  show sumZ (fun i => zz m N T t c w g a x (T * j + i + 1)) T = w j * sumG (g j) (a j) m N t x T
  rw [sumG_sumZ, sumZ_mulL]
  refine sumZ_congr _ _ T (fun i hi => ?_)
  show w (dv T (T * j + i)) * g (dv T (T * j + i)) (md T (T * j + i))
      (resL (a (dv T (T * j + i))) m N t (md T (T * j + i)) x t) = w j * g j i (resL (a j) m N t i x t)
  rw [blk_dv T j i hi, blk_md T j i hi]

/-- the terms of a next-layer gate. -/
def gL (n T t k : Nat) (c : Int) (w : Nat → Int) (g : Nat → Nat → List Nat → Int) (ii : Nat) (l : List Nat) : Int :=
  cond (Nat.blt ii (n ^ k)) ((-1) * rd n T t c w g ii k l) 1

/-- **one more MOD_p layer.** -/
theorem layer_rep (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N T t S : Nat) (c : Nat → Nat)
    (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (h : RepF k m N T t S F) :
    RepU k m N ((T * S + 1) ^ k + 1) (k * t) (layF k S c w F) := by
  obtain ⟨g, a, K, hg⟩ := h
  refine ⟨fun u => gL (T * S + 1) T t k (c u : Int) (fun j => (w u j : Int)) g,
    fun _ => aL (T * S + 1) T t k a,
    fun u x => fK k (c u + sumN (fun j => w u j * bv (F j x)) S) -
      powQ (sumZ (zz m N T t (c u : Int) (fun j => (w u j : Int)) g a x) (T * S + 1)) ((k + 1 : Nat) : Int)
        (sumZ (fun j => (w u j : Int) * K j x) S) k, fun u x => ?_⟩
  have hV : ((c u + sumN (fun j => w u j * bv (F j x)) S : Nat) : Int) =
      sumZ (zz m N T t (c u : Int) (fun j => (w u j : Int)) g a x) (T * S + 1) +
        ((k + 1 : Nat) : Int) * sumZ (fun j => (w u j : Int) * K j x) S := by
    rw [zz_sum]
    show (c u : Int) + ((sumN (fun j => w u j * bv (F j x)) S : Nat) : Int) = _
    rw [sumN_cast]
    have e2 : sumZ (fun j => ((w u j * bv (F j x) : Nat) : Int)) S =
        sumZ (fun j => (w u j : Int) * sumG (g j) (a j) m N t x T + ((k + 1 : Nat) : Int) * ((w u j : Int) * K j x)) S :=
      sumZ_congr _ _ S (fun j hj => by
        show (w u j : Int) * ((bv (F j x) : Nat) : Int) = _
        rw [hg j hj x]
        generalize sumG (g j) (a j) m N t x T = A
        generalize ((k + 1 : Nat) : Int) = P
        generalize K j x = Q
        generalize ((w u j : Nat) : Int) = W
        lib_int)
    rw [e2, sumZ_lin]
    generalize sumZ (fun j => (w u j : Int) * sumG (g j) (a j) m N t x T) S = A
    generalize ((k + 1 : Nat) : Int) = P
    generalize sumZ (fun j => (w u j : Int) * K j x) S = Q
    generalize ((c u : Nat) : Int) = C
    lib_int
  show ((bv (Nat.beq (md (k + 1) (c u + sumN (fun j => w u j * bv (F j x)) S)) 0) : Nat) : Int) = _
  rw [bv_cast, fermat_ind k hk hp, LibAccGTPowZ.pwZ_cast, hV, pow_shift, powZ_expand, sumG_sumZ]
  rw [LibAccGTPowZ.sumZ_shift _ ((T * S + 1) ^ k) 1]
  have e3 : sumZ (fun i => gL (T * S + 1) T t k (c u : Int) (fun j => (w u j : Int)) g i
        (resL (aL (T * S + 1) T t k a) m N (k * t) i x (k * t))) ((T * S + 1) ^ k) =
      (-1) * sumZ (fun i => prodZ (zz m N T t (c u : Int) (fun j => (w u j : Int)) g a x) (T * S + 1) i k)
        ((T * S + 1) ^ k) := by
    rw [sumZ_mulL]
    exact sumZ_congr _ _ _ (fun i hi => by
      unfold gL
      rw [show Nat.blt i ((T * S + 1) ^ k) = true from ble_true (i + 1) _ hi,
        rd_eq (T * S + 1) T t k m N _ _ g a x i k (Nat.le_refl k), prodQZ_eq]; rfl)
  have e4 : sumZ (fun j => gL (T * S + 1) T t k (c u : Int) (fun j => (w u j : Int)) g ((T * S + 1) ^ k + j)
        (resL (aL (T * S + 1) T t k a) m N (k * t) ((T * S + 1) ^ k + j) x (k * t))) 1 = 1 := by
    show 0 + gL (T * S + 1) T t k (c u : Int) (fun j => (w u j : Int)) g ((T * S + 1) ^ k + 0) _ = 1
    unfold gL
    rw [show Nat.blt ((T * S + 1) ^ k + 0) ((T * S + 1) ^ k) = false from ble_false _]; rfl
  rw [e3, e4]
  dsimp only
  generalize sumZ (fun i => prodZ (zz m N T t (c u : Int) (fun j => (w u j : Int)) g a x) (T * S + 1) i k)
    ((T * S + 1) ^ k) = A
  generalize ((k + 1 : Nat) : Int) = P
  generalize fK k (c u + sumN (fun j => w u j * bv (F j x)) S) = B
  generalize powQ (sumZ (zz m N T t (c u : Int) (fun j => (w u j : Int)) g a x) (T * S + 1)) P
    (sumZ (fun j => (w u j : Int) * K j x) S) k = Q
  lib_int

end LibAccGTLayer

#print axioms LibAccGTLayer.sumG_sumZ
#print axioms LibAccGTLayer.sumZ_front
#print axioms LibAccGTLayer.sumZ_lin
#print axioms LibAccGTLayer.sumN_cast
#print axioms LibAccGTLayer.bv_cast
#print axioms LibAccGTLayer.take_resL
#print axioms LibAccGTLayer.drop_resL
#print axioms LibAccGTLayer.aL_eq
#print axioms LibAccGTLayer.prodQZ_succ
#print axioms LibAccGTLayer.prodQZ_eq
#print axioms LibAccGTLayer.rd_eq
#print axioms LibAccGTLayer.zz_sum
#print axioms LibAccGTLayer.repU_repF
#print axioms LibAccGTLayer.layer_rep
