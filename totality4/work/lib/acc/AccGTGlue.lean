/-
  lib/acc/AccGTGlue.lean — T46 shared library, P vs NP cell 5' (round 1621): a deterministic, weak form of
  Grolmusz–Tardos Theorem 3.7 for AND (SIAM J. Comput. 29 (2000), p. 1215). A circuit "mod-p sum of S terms, each an
  arbitrary function of the residues modulo m of t linear forms" computing AND on N = m + p^j variables (p = k + 1
  prime, k > 0) needs m^(S·t) · (m − 1) ≥ N (and_size). Proof: AccGTForms.t_forms on all S·t forms gives a class of m
  variables that every form ignores modulo m; reading the class as one coordinate and the other N − m = p^j variables
  as single coordinates (xOf, weight_xOf) turns AND into AccGTMix.mixF of AND, each term misses the class coordinate
  (G_indep), and the signed-sum identity of AccGTMix (alt_mix, AccNotPSimple.delta_ppow) gives 1 ≡ 0 (mod p).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTMix

namespace LibAccGTGlue
open LibMod LibAccPSimple LibAccPSimSym LibAccDeltaP LibAccNotPSimple LibAccGTClust LibAccGTPigeon LibAccGTClass
  LibAccGTForms LibAccGTMix

def len : List Bool → Nat
  | [] => 0
  | _ :: y => len y + 1

def getB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: y, r + 1 => getB y r

def hd (y : List Bool) : Bool := getB y 0

def tl : List Bool → List Bool
  | [] => []
  | _ :: y => y

/-- Σ_{q<r} [bit q of t]. -/
def sumT (t : List Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => sumT t r + bv (getB t r)

theorem sumT_cons (b : Bool) (t : List Bool) : ∀ r, sumT (b :: t) (r + 1) = bv b + sumT t r
  | 0 => by show 0 + bv b = bv b + 0; rw [Nat.zero_add]; rfl
  | r + 1 => by
    show sumT (b :: t) (r + 1) + bv (getB t r) = bv b + (sumT t r + bv (getB t r))
    rw [sumT_cons b t r, Nat.add_assoc]

theorem wt_cons (b : Bool) (t : List Bool) : wt (b :: t) = bv b + wt t := by
  cases b with
  | false => show wt t = 0 + wt t; rw [Nat.zero_add]
  | true => show wt t + 1 = 1 + wt t; rw [Nat.add_comm]

theorem sumT_wt : ∀ t : List Bool, sumT t (len t) = wt t
  | [] => rfl
  | b :: t => by
    show sumT (b :: t) (len t + 1) = wt (b :: t)
    rw [sumT_cons, sumT_wt t, wt_cons]

/-- signed sums only look at words of length n. -/
theorem alt_congr_len : ∀ (n : Nat) (f g : List Bool → Int), (∀ y, len y = n → f y = g y) → altS f n = altS g n
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    show altS (fun y => f (false :: y)) n - altS (fun y => f (true :: y)) n =
      altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n
    rw [alt_congr_len n (fun y => f (false :: y)) (fun y => g (false :: y)) (fun y hy => h (false :: y) (by show len y + 1 = n + 1; rw [hy])),
      alt_congr_len n (fun y => f (true :: y)) (fun y => g (true :: y)) (fun y hy => h (true :: y) (by show len y + 1 = n + 1; rw [hy]))]

/-- how many of the first n variables are not chosen. -/
def nN (K s : Nat) (κ : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nN K s κ v n + cond (isFK K s κ v n) 0 1

theorem nF_nN (K s : Nat) (κ : Nat → Nat) (v : Nat) : ∀ n, nFK K s κ v n + nN K s κ v n = n
  | 0 => rfl
  | n + 1 => by
    show nFK K s κ v n + cond (isFK K s κ v n) 1 0 + (nN K s κ v n + cond (isFK K s κ v n) 0 1) = n + 1
    have ih := nF_nN K s κ v n
    cases isFK K s κ v n with
    | true =>
      show nFK K s κ v n + 1 + (nN K s κ v n + 0) = n + 1
      generalize nFK K s κ v n = A at ih ⊢; generalize nN K s κ v n = B at ih ⊢; rw [← ih]; lib_nat
    | false =>
      show nFK K s κ v n + 0 + (nN K s κ v n + 1) = n + 1
      generalize nFK K s κ v n = A at ih ⊢; generalize nN K s κ v n = B at ih ⊢; rw [← ih]; lib_nat

/-- the class assignment: class N is the head bit, every other class c is the (nN c)-th tail bit. -/
def zOf (K s : Nat) (κ : Nat → Nat) (v N : Nat) (y : List Bool) (c : Nat) : Bool :=
  cond (Nat.beq c N) (hd y) (getB (tl y) (nN K s κ v c))

def xOf (K s : Nat) (κ : Nat → Nat) (v N : Nat) (y : List Bool) (i : Nat) : Bool :=
  zOf K s κ v N y (sigK K s κ v N i)

/-- **the weight of the variable vector: chosen ones read the head, the others read the tail in order.** -/
theorem weight_xOf (K s : Nat) (κ : Nat → Nat) (v N : Nat) (y : List Bool) : ∀ n, n ≤ N →
    linF (fun _ => 1) (xOf K s κ v N y) n = nFK K s κ v n * bv (hd y) + sumT (tl y) (nN K s κ v n)
  | 0, _ => by show 0 = 0 * bv (hd y) + 0; rw [Nat.zero_mul]
  | n + 1, h => by
    have ih := weight_xOf K s κ v N y n (Nat.le_of_succ_le h)
    have hn : n ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h)
    show linF (fun _ => 1) (xOf K s κ v N y) n + 1 * bv (xOf K s κ v N y n) =
      (nFK K s κ v n + cond (isFK K s κ v n) 1 0) * bv (hd y) + sumT (tl y) (nN K s κ v n + cond (isFK K s κ v n) 0 1)
    rw [ih]
    unfold xOf sigK
    cases hf : isFK K s κ v n with
    | true =>
      show nFK K s κ v n * bv (hd y) + sumT (tl y) (nN K s κ v n) + 1 * bv (cond (Nat.beq N N) (hd y) (getB (tl y) (nN K s κ v N))) =
        (nFK K s κ v n + 1) * bv (hd y) + sumT (tl y) (nN K s κ v n + 0)
      rw [beq_self N]
      show nFK K s κ v n * bv (hd y) + sumT (tl y) (nN K s κ v n) + 1 * bv (hd y) =
        (nFK K s κ v n + 1) * bv (hd y) + sumT (tl y) (nN K s κ v n)
      generalize nFK K s κ v n = A; generalize sumT (tl y) (nN K s κ v n) = B; generalize bv (hd y) = c; lib_nat
    | false =>
      show nFK K s κ v n * bv (hd y) + sumT (tl y) (nN K s κ v n) + 1 * bv (cond (Nat.beq n N) (hd y) (getB (tl y) (nN K s κ v n))) =
        (nFK K s κ v n + 0) * bv (hd y) + sumT (tl y) (nN K s κ v n + 1)
      cases hb : Nat.beq n N with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hn
      | false =>
        show nFK K s κ v n * bv (hd y) + sumT (tl y) (nN K s κ v n) + 1 * bv (getB (tl y) (nN K s κ v n)) =
          (nFK K s κ v n + 0) * bv (hd y) + (sumT (tl y) (nN K s κ v n) + bv (getB (tl y) (nN K s κ v n)))
        generalize nFK K s κ v n * bv (hd y) = A; generalize sumT (tl y) (nN K s κ v n) = B
        generalize bv (getB (tl y) (nN K s κ v n)) = c
        lib_nat

/-- linF only looks at the values of x below n. -/
theorem linF_congr (a : Nat → Nat) (x x' : Nat → Bool) : ∀ n, (∀ i, i < n → x i = x' i) → linF a x n = linF a x' n
  | 0, _ => rfl
  | n + 1, h => by
    show linF a x n + a n * bv (x n) = linF a x' n + a n * bv (x' n)
    rw [linF_congr a x x' n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- flipping the head bit is updating class N. -/
theorem xOf_flip (K s : Nat) (κ : Nat → Nat) (v N : Nat) (y : List Bool) (i : Nat) :
    xOf K s κ v N (flipAt 0 y) i = upd (zOf K s κ v N y) N (hd (flipAt 0 y)) (sigK K s κ v N i) := by
  unfold xOf zOf upd
  cases y with
  | nil =>
    show cond (Nat.beq (sigK K s κ v N i) N) false (getB [] (nN K s κ v (sigK K s κ v N i))) =
      cond (Nat.beq (sigK K s κ v N i) N) false (cond (Nat.beq (sigK K s κ v N i) N) false (getB [] (nN K s κ v (sigK K s κ v N i))))
    cases Nat.beq (sigK K s κ v N i) N with
    | true => rfl
    | false => rfl
  | cons b t =>
    show cond (Nat.beq (sigK K s κ v N i) N) (!b) (getB t (nN K s κ v (sigK K s κ v N i))) =
      cond (Nat.beq (sigK K s κ v N i) N) (!b) (cond (Nat.beq (sigK K s κ v N i) N) b (getB t (nN K s κ v (sigK K s κ v N i))))
    cases Nat.beq (sigK K s κ v N i) N with
    | true => rfl
    | false => rfl

/-- if the signed sum of mixF of AND on m + p^j variables is a multiple of p, contradiction. -/
theorem contra_of_alt (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (j m : Nat) (hm : 0 < m) (A : Int)
    (h1 : altS (mixF (andF (m + (k + 1) ^ j)) m) ((k + 1) ^ j + 1) = ((k + 1 : Nat) : Int) * A) : False := by
  rw [alt_mix (andF (m + (k + 1) ^ j)) m ((k + 1) ^ j)] at h1
  obtain ⟨K1, e1⟩ := delta_ppow k hp j (andF (m + (k + 1) ^ j)) 0
  obtain ⟨K2, e2⟩ := delta_ppow k hp j (andF (m + (k + 1) ^ j)) m
  rw [e1, e2, Nat.zero_add] at h1
  have hs : 0 < (k + 1) ^ j := pow_pos' (k + 1) (Nat.succ_pos k) j
  have n0 : (0 : Nat) ≠ m + (k + 1) ^ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _))
  have n1 : (k + 1) ^ j ≠ m + (k + 1) ^ j := by
    intro e
    have e' : (k + 1) ^ j + 0 = (k + 1) ^ j + m := e.trans (Nat.add_comm m _)
    exact absurd (cancel_l _ 0 m e').symm (Nat.ne_of_gt hm)
  have n2 : m ≠ m + (k + 1) ^ j := by
    intro e
    have e' : m + 0 = m + (k + 1) ^ j := e
    exact absurd (cancel_l m 0 _ e').symm (Nat.ne_of_gt hs)
  rw [andF_ne n0, andF_ne n1, andF_ne n2, andF_self] at h1
  have h2 : (1 : Int) = ((k + 1 : Nat) : Int) * (A - K1 + K2) := by
    revert h1
    generalize ((k + 1 : Nat) : Int) = P
    intro h1
    calc (1 : Int) = (0 - 0 + P * K1 - (0 - 1 + P * K2)) - P * K1 + P * K2 := by lib_int
      _ = P * A - P * K1 + P * K2 := by rw [h1]
      _ = P * (A - K1 + K2) := by lib_int
  exact one_not_mul k hk _ h2

/-- the residues modulo m of forms i·t + j, j < jj, of x (as a list). -/
def resL (a : Nat → Nat → Nat) (m N t i : Nat) (x : Nat → Bool) : Nat → List Nat
  | 0 => []
  | jj + 1 => md m (linF (a (i * t + jj)) x N) :: resL a m N t i x jj

/-- the circuit: Σ_{i<S} g_i (residues of the t forms of term i). -/
def sumG (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m N t : Nat) (x : Nat → Bool) : Nat → Int
  | 0 => 0
  | S + 1 => sumG g a m N t x S + g S (resL a m N t S x t)

theorem resL_eq (a : Nat → Nat → Nat) (m N t i : Nat) (x x' : Nat → Bool) : ∀ jj,
    (∀ q, q < jj → md m (linF (a (i * t + q)) x N) = md m (linF (a (i * t + q)) x' N)) →
    resL a m N t i x jj = resL a m N t i x' jj
  | 0, _ => rfl
  | jj + 1, h => by
    show md m (linF (a (i * t + jj)) x N) :: resL a m N t i x jj = md m (linF (a (i * t + jj)) x' N) :: resL a m N t i x' jj
    rw [h jj (Nat.lt_succ_self jj), resL_eq a m N t i x x' jj (fun q hq => h q (Nat.lt_succ_of_lt hq))]

theorem idx_lt (i j t S : Nat) (hi : i < S) (hj : j < t) : i * t + j < S * t := by
  have h1 : i * t + j < i * t + t := Nat.add_lt_add_left hj _
  have h2 : i * t + t = (i + 1) * t := (Nat.succ_mul i t).symm
  have h3 : (i + 1) * t ≤ S * t := Nat.mul_le_mul_right t hi
  exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

theorem cond_bv (b : Bool) (m : Nat) : cond b m 0 = m * bv b := by
  cases b with
  | false => show 0 = m * 0; rw [Nat.mul_zero]
  | true => show m = m * 1; rw [Nat.mul_one]

/-- **deterministic Grolmusz–Tardos for AND: a mod-p sum of S terms, each a function of the residues modulo m of t
  linear forms, computing AND on m + p^j variables (p = k + 1 prime, k > 0) has m^(S·t) · (m − 1) ≥ m + p^j.** -/
theorem and_size (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (m k' : Nat) (hk' : k' + 1 = m) (j t S : Nat)
    (a : Nat → Nat → Nat) (g : Nat → List Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, andF (m + (k + 1) ^ j) (linF (fun _ => 1) x (m + (k + 1) ^ j)) =
      sumG g a m (m + (k + 1) ^ j) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ (m ^ (S * t) * k' < m + (k + 1) ^ j) := by
  intro hlt
  have hm : 0 < m := by rw [← hk']; exact Nat.succ_pos k'
  obtain ⟨v, hcl, hind⟩ := t_forms m hm (S * t) a k' (m + (k + 1) ^ j) hk' hlt
  -- notation
  generalize hN : m + (k + 1) ^ j = N at hf hcl hind
  generalize hK : m ^ (S * t) = K at hcl hind
  generalize hκ : enc m a (S * t) = κ at hcl hind
  have hnF : nFK K m κ v N = m := by rw [← clN_sigK K m κ v N N (Nat.le_refl N)]; exact hcl
  have hnN : nN K m κ v N = (k + 1) ^ j := by
    have e := nF_nN K m κ v N
    rw [hnF] at e
    exact cancel_l m _ _ (e.trans hN.symm)
  let G : Nat → List Bool → Int := fun i y => g i (resL a m N t i (xOf K m κ v N y) t)
  let kY : List Bool → Int := fun y => kk (xOf K m κ v N y)
  have hsum : ∀ y, ∀ S', sumF G S' y = sumG g a m N t (xOf K m κ v N y) S' := by
    intro y S'
    induction S' with
    | zero => rfl
    | succ S' ih => show sumF G S' y + G S' y = sumG g a m N t (xOf K m κ v N y) S' + g S' (resL a m N t S' (xOf K m κ v N y) t); rw [ih]
  have hG : ∀ i, i < S → (fun _ => 0) i < (k + 1) ^ j + 1 ∧ Indep ((fun _ => 0) i) (G i) := by
    intro i hi
    refine ⟨Nat.succ_pos _, fun y => ?_⟩
    show g i (resL a m N t i (xOf K m κ v N (flipAt 0 y)) t) = g i (resL a m N t i (xOf K m κ v N y) t)
    rw [resL_eq a m N t i (xOf K m κ v N (flipAt 0 y)) (xOf K m κ v N y) t (fun q hq => by
      rw [linF_congr (a (i * t + q)) (xOf K m κ v N (flipAt 0 y))
        (fun i' => upd (zOf K m κ v N y) N (hd (flipAt 0 y)) (sigK K m κ v N i')) N
        (fun i' _ => xOf_flip K m κ v N y i')]
      exact hind (i * t + q) (idx_lt i q t S hi hq) (zOf K m κ v N y) (hd (flipAt 0 y)))]
  have hlen : altS (mixF (andF N) m) ((k + 1) ^ j + 1) =
      altS (fun y => sumF G S y + ((k + 1 : Nat) : Int) * kY y) ((k + 1) ^ j + 1) := by
    refine alt_congr_len _ _ _ (fun y hy => ?_)
    cases y with
    | nil => exact absurd hy (Nat.ne_of_lt (Nat.succ_pos _))
    | cons b tt =>
      have htt : len tt = (k + 1) ^ j := Nat.succ.inj hy
      show andF N (cond b m 0 + wt tt) = sumF G S (b :: tt) + ((k + 1 : Nat) : Int) * kk (xOf K m κ v N (b :: tt))
      rw [hsum, ← hf, weight_xOf K m κ v N (b :: tt) N (Nat.le_refl N), hnF, hnN, cond_bv]
      show andF N (m * bv b + wt tt) = andF N (m * bv b + sumT tt ((k + 1) ^ j))
      rw [← htt, sumT_wt]
  have h1 := alt_psimple ((k + 1 : Nat) : Int) ((k + 1) ^ j + 1) S G (fun _ => 0) hG
    (fun y => sumF G S y + ((k + 1 : Nat) : Int) * kY y) kY (fun _ => rfl)
  rw [← hlen, ← hN] at h1
  exact contra_of_alt k hp hk j m hm _ h1

end LibAccGTGlue

#print axioms LibAccGTGlue.sumT_cons
#print axioms LibAccGTGlue.wt_cons
#print axioms LibAccGTGlue.sumT_wt
#print axioms LibAccGTGlue.alt_congr_len
#print axioms LibAccGTGlue.nF_nN
#print axioms LibAccGTGlue.weight_xOf
#print axioms LibAccGTGlue.linF_congr
#print axioms LibAccGTGlue.xOf_flip
#print axioms LibAccGTGlue.contra_of_alt
#print axioms LibAccGTGlue.resL_eq
#print axioms LibAccGTGlue.idx_lt
#print axioms LibAccGTGlue.cond_bv
#print axioms LibAccGTGlue.and_size
