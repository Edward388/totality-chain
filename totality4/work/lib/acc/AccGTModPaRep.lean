/-
  lib/acc/AccGTModPaRep.lean — T46 shared library, P vs NP cell 5' (round 1663, MixLB route (g1), step 3): a layer of
  U MOD_{p^e} gates over a family F with a uniform mod-p representation (RepU, T >= 1 terms over t forms) has one
  too (modpa_rep), through three layers already handled: AND gates of fan-in D on the p^i-element sub-lists of the
  wires (padded with the constant true wire; pad_and), MOD_p gates that add the AND gates of one block (block_sum,
  sumP_nth), and AND gates of fan-in e (andL_anyS). Gate n = M (e u + i) + r is the r-th sub-list of gate u, level i.
  The bound: (((T^D) M e U + 1)^k + 1)^e terms over e k D t forms, for p = k + 1 prime, every p^i <= D (i < e) and at
  most M sub-lists per gate and level. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTModPa
import lib.BoolNat
import lib.acc.AccZs4G
import lib.acc.AccUnitFam

namespace LibAccGTModPaRep
open LibMod LibBinom LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTAnd LibAccGTSubs LibAccGTModPa
open LibAccFermatInd LibAccLucasB
open LibAccCoverB (sumN)
open LibAccBlkSum (sum_shift sum_blocks blk_md blk_dv)

def nthN (d : Nat) : List Nat → Nat → Nat
  | [], _ => d
  | a :: Q, q => match q with
    | 0 => a
    | q + 1 => nthN d Q q

def nthL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | Q :: L, r => match r with
    | 0 => Q
    | r + 1 => nthL L r

theorem sumN_front (f : Nat → Nat) : ∀ n, sumN f (n + 1) = f 0 + sumN (fun i => f (i + 1)) n
  | 0 => by
    show 0 + f 0 = f 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show sumN f (n + 1) + f (n + 1) = f 0 + (sumN (fun i => f (i + 1)) n + f (n + 1))
    rw [sumN_front f n, Nat.add_assoc]

theorem nthL_mem : ∀ (L : List (List Nat)) (r : Nat), r < lenS L → nthL L r ∈ L
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | Q :: L, r + 1, h => List.Mem.tail Q (nthL_mem L r (Nat.lt_of_succ_lt_succ h))

theorem sumP_nth (f : Nat → Bool) : ∀ L : List (List Nat), sumP f L = sumN (fun r => prodB f (nthL L r)) (lenS L)
  | [] => rfl
  | Q :: L => by
    show prodB f Q + sumP f L = sumN (fun r => prodB f (nthL (Q :: L) r)) (lenS L + 1)
    rw [sumN_front, sumP_nth f L]
    rfl

theorem andL_true : ∀ (D : Nat) (f : Nat → Bool), (∀ q, f q = true) → andL D f = true
  | 0, _, _ => rfl
  | D + 1, f, h => by
    show (f 0 && andL D (fun q => f (q + 1))) = true
    rw [h 0, andL_true D (fun q => f (q + 1)) (fun q => h (q + 1))]
    rfl

theorem bv_and2 (a b : Bool) : bv (a && b) = bv a * bv b := by
  cases a <;> cases b <;> rfl

/-- **a padded AND of fan-in D is the product over the list.** -/
theorem pad_and (S : Nat) (f : Nat → Bool) (hS : f S = true) : ∀ (Q : List Nat) (D : Nat), lenW Q ≤ D →
    bv (andL D (fun q => f (nthN S Q q))) = prodB f Q
  | [], D, _ => by
    rw [andL_true D (fun q => f (nthN S [] q)) (fun _ => hS)]
    rfl
  | a :: Q, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: Q, D + 1, h => by
    show bv (f a && andL D (fun q => f (nthN S Q q))) = bv (f a) * prodB f Q
    rw [bv_and2, pad_and S f hS Q D (Nat.le_of_succ_le_succ h)]

theorem andL_congr : ∀ (e : Nat) (f g : Nat → Bool), (∀ i, i < e → f i = g i) → andL e f = andL e g
  | 0, _, _, _ => rfl
  | e + 1, f, g, h => by
    show (f 0 && andL e (fun q => f (q + 1))) = (g 0 && andL e (fun q => g (q + 1)))
    rw [h 0 (Nat.zero_lt_succ e), andL_congr e (fun q => f (q + 1)) (fun q => g (q + 1))
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem andL_snoc : ∀ (e : Nat) (h : Nat → Bool), andL (e + 1) h = (andL e h && h e)
  | 0, h => by
    show (h 0 && true) = (true && h 0)
    cases h 0 <;> rfl
  | e + 1, h => by
    show (h 0 && andL (e + 1) (fun q => h (q + 1))) = ((h 0 && andL e (fun q => h (q + 1))) && h (e + 1))
    rw [andL_snoc e (fun q => h (q + 1))]
    cases h 0 <;> cases andL e (fun q => h (q + 1)) <;> cases h (e + 1) <;> rfl

theorem andL_anyS (p : Nat) (ws : List Nat) (f : Nat → Bool) : ∀ e,
    andL e (fun i => !(modB p (sumP f (subs ws (pp p i))))) = !(anyS p ws f e)
  | 0 => rfl
  | e + 1 => by
    rw [andL_snoc, andL_anyS p ws f e]
    show (!(anyS p ws f e) && !(modB p (sumP f (subs ws (pp p e))))) =
      !(anyS p ws f e || modB p (sumP f (subs ws (pp p e))))
    cases anyS p ws f e <;> cases modB p (sumP f (subs ws (pp p e))) <;> rfl

/-- the weight of block v: the first L positions. -/
def wB (M v L n : Nat) : Nat := cond (Nat.beq (dv M n) v && Nat.ble (md M n + 1) L) 1 0

theorem split_lt (b : Nat → Nat) (L M : Nat) (hLM : L ≤ M) :
    sumN (fun p => cond (Nat.ble (p + 1) L) 1 0 * b p) M = sumN b L := by
  obtain ⟨d, hd⟩ := Nat.le.dest hLM
  rw [← hd, sum_shift]
  rw [LibAccZs4G.zsum (fun p => cond (Nat.ble (L + p + 1) L) 1 0 * b (L + p)) d
    (fun i _ => by rw [LibBoolNat.gt_ble (Nat.lt_succ_of_le (Nat.le_add_right L i))]; exact Nat.zero_mul _), Nat.add_zero]
  exact LibAccCoverB.sum_congr _ _ L (fun i hi => by rw [LibDerange.ble_true (i + 1) L hi]; exact Nat.one_mul _)

theorem single (X v : Nat) : ∀ B, v < B → sumN (fun C => cond (Nat.beq C v) X 0) B = X
  | 0, h => absurd h (Nat.not_lt_zero _)
  | B + 1, h => by
    show sumN (fun C => cond (Nat.beq C v) X 0) B + cond (Nat.beq B v) X 0 = X
    match Nat.le.dest (Nat.le_of_lt_succ h) with
    | ⟨0, hv⟩ =>
      rw [Nat.add_zero] at hv
      rw [hv, LibMod.beq_self, LibAccZs4G.zsum _ B (fun i hi => by
        rw [LibMobius.beq_ne (Nat.ne_of_lt hi)]; rfl)]
      exact Nat.zero_add X
    | ⟨d + 1, hv⟩ =>
      have hvB : v < B := by rw [← hv]; exact Nat.succ_le_succ (Nat.le_add_right v d)
      rw [single X v B hvB, LibMobius.beq_ne (Nat.ne_of_lt hvB).symm]
      rfl

/-- **only block v counts.** -/
theorem block_sum (M B v L : Nat) (hv : v < B) (hLM : L ≤ M) (a : Nat → Nat) :
    sumN (fun n => wB M v L n * a n) (M * B) = sumN (fun r => a (M * v + r)) L := by
  rw [sum_blocks]
  have e : ∀ C, sumN (fun p => wB M v L (M * C + p) * a (M * C + p)) M =
      cond (Nat.beq C v) (sumN (fun r => a (M * v + r)) L) 0 := by
    intro C
    have e1 : ∀ p, p < M → wB M v L (M * C + p) = cond (Nat.beq C v && Nat.ble (p + 1) L) 1 0 := by
      intro p hp
      show cond (Nat.beq (dv M (M * C + p)) v && Nat.ble (md M (M * C + p) + 1) L) 1 0 = _
      rw [blk_dv M C p hp, blk_md M C p hp]
    rw [LibAccCoverB.sum_congr _ (fun p => cond (Nat.beq C v && Nat.ble (p + 1) L) 1 0 * a (M * C + p)) M
      (fun p hp => by rw [e1 p hp])]
    cases hc : Nat.beq C v with
    | false =>
      exact LibAccZs4G.zsum _ M (fun i _ => Nat.zero_mul _)
    | true =>
      have hC : C = v := LibMod.beq_true hc
      rw [hC]
      exact split_lt (fun p => a (M * v + p)) L M hLM
  rw [LibAccCoverB.sum_congr _ _ B (fun C _ => e C)]
  exact single _ v B hv

/-- the constant true wire S added to F. -/
def gE (S : Nat) (g : Nat → Nat → List Nat → Int) (j : Nat) : Nat → List Nat → Int :=
  cond (Nat.beq j S) (fun i _ => cond (Nat.beq i 0) 1 0) (g j)

theorem sumG_one (a : Nat → Nat → Nat) (m N t : Nat) (x : Nat → Bool) : ∀ T,
    sumG (fun i (_ : List Nat) => (cond (Nat.beq i 0) 1 0 : Int)) a m N t x (T + 1) = 1
  | 0 => rfl
  | T + 1 => by
    show sumG (fun i (_ : List Nat) => (cond (Nat.beq i 0) 1 0 : Int)) a m N t x (T + 1) + cond (Nat.beq (T + 1) 0) 1 0 = 1
    rw [sumG_one a m N t x T]
    rfl

theorem ext_rep (k m N T t S : Nat) (F : Nat → (Nat → Bool) → Bool) (h : RepU k m N (T + 1) t F) :
    RepU k m N (T + 1) t (fun j x => ext S F x j) := by
  obtain ⟨g, a, K, hg⟩ := h
  refine ⟨gE S g, a, fun j x => cond (Nat.beq j S) 0 (K j x), fun j x => ?_⟩
  show ((bv (cond (Nat.beq j S) true (F j x)) : Nat) : Int) =
    sumG (cond (Nat.beq j S) (fun i _ => cond (Nat.beq i 0) 1 0) (g j)) (a j) m N t x (T + 1) +
      ((k + 1 : Nat) : Int) * cond (Nat.beq j S) 0 (K j x)
  cases Nat.beq j S with
  | true =>
    show (1 : Int) = sumG (fun i (_ : List Nat) => (cond (Nat.beq i 0) 1 0 : Int)) (a j) m N t x (T + 1) + ((k + 1 : Nat) : Int) * 0
    rw [sumG_one, Int.mul_zero]
    rfl
  | false => exact hg j x

theorem repF_of (k m N T t U : Nat) (F G : Nat → (Nat → Bool) → Bool) (e : ∀ u, u < U → ∀ x, G u x = F u x)
    (h : RepU k m N T t F) : RepF k m N T t U G :=
  match h with
  | ⟨g, a, K, hg⟩ => ⟨g, a, K, fun j hj x => by rw [e j hj x]; exact hg j x⟩

/-- the sub-lists, levels and gates. -/
def subsOf (k e S M : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (n : Nat) : List Nat :=
  nthL (subs (wiresN S (c (dv e (dv M n))) (w (dv e (dv M n))) S) (pp (k + 1) (md e (dv M n)))) (md M n)

def σ1 (k e S M : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (n q : Nat) : Nat := nthN S (subsOf k e S M c w n) q

def Lv (k e S : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (v : Nat) : Nat :=
  lenS (subs (wiresN S (c (dv e v)) (w (dv e v)) S) (pp (k + 1) (md e v)))

def w2 (k e S M : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (v n : Nat) : Nat := wB M v (Lv k e S c w v) n

def σ3 (e u i : Nat) : Nat := e * u + i

/-- the three-layer circuit for the MOD_{p^e} layer. -/
def simG (k e S U M D : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) :
    Nat → (Nat → Bool) → Bool :=
  andG e (σ3 e) (layF k (M * (e * U)) (fun _ => 0) (w2 k e S M c w)
    (andG D (σ1 k e S M c w) (fun j x => ext S F x j)))

theorem sim_eq {k : Nat} (hp : LibZp.Prime1 k) (e S U M D : Nat) (c : Nat → Nat) (w : Nat → Nat → Nat)
    (F : Nat → (Nat → Bool) → Bool)
    (hM : ∀ u, u < U → ∀ i, i < e → lenS (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) ≤ M)
    (hD : ∀ i, i < e → pp (k + 1) i ≤ D) (u : Nat) (hu : u < U) (x : Nat → Bool) :
    modpaG k e S c w F u x = simG k e S U M D c w F u x := by
  rw [modpa_and hp, ← andL_anyS]
  show _ = andL e (fun i => layF k (M * (e * U)) (fun _ => 0) (w2 k e S M c w)
    (andG D (σ1 k e S M c w) (fun j x => ext S F x j)) (e * u + i) x)
  apply andL_congr
  intro i hi
  have hdv : dv e (e * u + i) = u := blk_dv e u i hi
  have hmd : md e (e * u + i) = i := blk_md e u i hi
  have hL : Lv k e S c w (e * u + i) = lenS (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) := by
    show lenS (subs (wiresN S (c (dv e (e * u + i))) (w (dv e (e * u + i))) S) (pp (k + 1) (md e (e * u + i)))) = _
    rw [hdv, hmd]
  have hLM : Lv k e S c w (e * u + i) ≤ M := by rw [hL]; exact hM u hu i hi
  show _ = Nat.beq (md (k + 1) (0 + sumN (fun n => wB M (e * u + i) (Lv k e S c w (e * u + i)) n *
    bv (andG D (σ1 k e S M c w) (fun j x => ext S F x j) n x)) (M * (e * U)))) 0
  rw [Nat.zero_add, block_sum M (e * U) (e * u + i) _ (LibAccUnitFam.blk_lt e u i U hu hi) hLM, hL]
  have hr : ∀ r, r < lenS (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) →
      bv (andG D (σ1 k e S M c w) (fun j x => ext S F x j) (M * (e * u + i) + r) x) =
      prodB (ext S F x) (nthL (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) r) := by
    intro r hr
    have hrM : r < M := Nat.lt_of_lt_of_le hr (hM u hu i hi)
    have hs : subsOf k e S M c w (M * (e * u + i) + r) = nthL (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) r := by
      show nthL (subs (wiresN S (c (dv e (dv M (M * (e * u + i) + r)))) (w (dv e (dv M (M * (e * u + i) + r)))) S)
        (pp (k + 1) (md e (dv M (M * (e * u + i) + r))))) (md M (M * (e * u + i) + r)) = _
      rw [blk_dv M (e * u + i) r hrM, blk_md M (e * u + i) r hrM, hdv, hmd]
    show bv (andL D (fun q => ext S F x (nthN S (subsOf k e S M c w (M * (e * u + i) + r)) q))) = _
    rw [hs]
    apply pad_and S (ext S F x)
    · show cond (Nat.beq S S) true (F S x) = true
      rw [LibMod.beq_self]
      rfl
    · rw [mem_subs_len _ _ _ (nthL_mem _ r hr)]
      exact hD i hi
  rw [LibAccCoverB.sum_congr _ _ _ hr, ← sumP_nth, modB_beq]
  cases Nat.beq (md (k + 1) (sumP (ext S F x) (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)))) 0 <;> rfl

/-- **a layer of U MOD_{p^e} gates over a RepU family is RepF.** -/
theorem modpa_rep (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N T t e S U M D : Nat) (c : Nat → Nat)
    (w : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (h : RepU k m N (T + 1) t F)
    (hM : ∀ u, u < U → ∀ i, i < e → lenS (subs (wiresN S (c u) (w u) S) (pp (k + 1) i)) ≤ M)
    (hD : ∀ i, i < e → pp (k + 1) i ≤ D) :
    RepF k m N ((((T + 1) ^ D * (M * (e * U)) + 1) ^ k + 1) ^ e) (e * (k * (D * t))) U (modpaG k e S c w F) := by
  have h1 := and_rep k m N (T + 1) t D (σ1 k e S M c w) _ (ext_rep k m N T t S F h)
  have h2 := layer_rep k hk hp m N ((T + 1) ^ D) (D * t) (M * (e * U)) (fun _ => 0) (w2 k e S M c w) _
    (repU_repF k m N _ _ _ _ h1)
  have h3 := and_rep k m N _ _ e (σ3 e) _ h2
  exact repF_of k m N _ _ U _ _ (fun u hu x => sim_eq hp e S U M D c w F hM hD u hu x) h3

end LibAccGTModPaRep

#print axioms LibAccGTModPaRep.sumN_front
#print axioms LibAccGTModPaRep.nthL_mem
#print axioms LibAccGTModPaRep.sumP_nth
#print axioms LibAccGTModPaRep.andL_true
#print axioms LibAccGTModPaRep.bv_and2
#print axioms LibAccGTModPaRep.pad_and
#print axioms LibAccGTModPaRep.andL_congr
#print axioms LibAccGTModPaRep.andL_snoc
#print axioms LibAccGTModPaRep.andL_anyS
#print axioms LibAccGTModPaRep.split_lt
#print axioms LibAccGTModPaRep.single
#print axioms LibAccGTModPaRep.block_sum
#print axioms LibAccGTModPaRep.sumG_one
#print axioms LibAccGTModPaRep.ext_rep
#print axioms LibAccGTModPaRep.repF_of
#print axioms LibAccGTModPaRep.sim_eq
#print axioms LibAccGTModPaRep.modpa_rep
