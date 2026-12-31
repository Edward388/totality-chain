/-
  lib/acc/AccLayerNorm.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (a) of window 5): the norm half
  of the per-layer bounds BdOK, in one closed form. Layer prime k + 1, seed tuples of length t with entries ≤ k, every
  gate reading at most F wires, every modK exponent at most E. With A = 2·F·k + 2^F and X = 1 + A^k, every gate
  polynomial in the wire variables has norm at most G0 = 1 + X^(t+E) (OR: 1 + Π(1 + sA^k), AND: Π(1 + (2 sA)^k),
  MOD (k+1)^e: 1 + Π(1 + C(F, ·)^k), pass: 1), and after substituting the flagged wires at most G0 · 2^Eb.
    EntLe, ent_vec, EntT, ent_tup, sA_le, pR_le, pN_le, cE_le, pE_le      pieces
    pow_le_exp, gateW_deg, gateW_norm, gate_norm, gQ_norm, layer_bdOK     gate and layer bounds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerDeg

namespace LibAccLayerNorm
open LibAccRSCount LibAccGoodSeed LibAccLucasB LibAccLayerC LibAccWirePol LibAccGatePolL LibAccGateI LibAccSubstI
  LibAccNormI LibAccDegI LibAccGateDeg LibAccGateNorm LibAccPrimeList LibAccDepthSeed LibAccDepthBd LibAccOrRS
  LibAccAndRS LibAccToLCGL LibAccLayerDeg LibAccGateRare LibAccEvalI

/-- every entry ≤ k. -/
def EntLe (k : Nat) : List Nat → Prop
  | [] => True
  | b :: a => b ≤ k ∧ EntLe k a

theorem ent_vec (k : Nat) : ∀ (n : Nat) (a : List Nat), VecB (k + 1) n a → EntLe k a
  | 0, a, h => by rw [show a = [] from h]; trivial
  | n + 1, a, h => by
    match a, h with
    | b :: a, ⟨h1, h2⟩ => exact ⟨Nat.le_of_lt_succ h1, ent_vec k n a h2⟩

def EntT (k : Nat) : List (List Nat) → Prop
  | [] => True
  | a :: s => EntLe k a ∧ EntT k s

theorem ent_tup (k n : Nat) : ∀ (t : Nat) (s : List (List Nat)), TupB (k + 1) n t s → EntT k s
  | 0, s, h => by rw [show s = [] from h]; trivial
  | t + 1, s, h => by
    match s, h with
    | a :: s, ⟨h1, h2⟩ => exact ⟨ent_vec k n a h1, ent_tup k n t s h2⟩

theorem hd_le (k : Nat) : ∀ a : List Nat, EntLe k a → hd a ≤ k
  | [], _ => Nat.zero_le k
  | _ :: _, h => h.1

theorem ent_tl (k : Nat) : ∀ a : List Nat, EntLe k a → EntLe k (tl a)
  | [], _ => trivial
  | _ :: _, h => h.2

theorem sA_le (k : Nat) : ∀ (ys a : List Nat), EntLe k a → sA ys a ≤ ys.length * k
  | [], _, _ => Nat.zero_le _
  | _ :: ys, a, h => by
    show hd a + sA ys (tl a) ≤ (ys.length + 1) * k
    have e : (ys.length + 1) * k = k + ys.length * k := by generalize ys.length = m; lib_nat
    rw [e]
    exact Nat.add_le_add (hd_le k a h) (sA_le k ys (tl a) (ent_tl k a h))

theorem pow_succ' (x n : Nat) : x ^ (n + 1) = x * x ^ n := by
  show x ^ n * x = x * x ^ n
  exact Nat.mul_comm _ _

theorem pR_le (k : Nat) (ys : List Nat) : ∀ s : List (List Nat), EntT k s →
    pR k ys s ≤ (1 + (ys.length * k) ^ k) ^ s.length
  | [], _ => Nat.le_refl 1
  | a :: s, ⟨h1, h2⟩ => by
    show (1 + sA ys a ^ k) * pR k ys s ≤ (1 + (ys.length * k) ^ k) ^ (s.length + 1)
    rw [pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add_left (pow_le_base (sA_le k ys a h1) k) 1) (pR_le k ys s h2)

theorem pN_le (k : Nat) (ys : List Nat) : ∀ s : List (List Nat), EntT k s →
    pN k ys s ≤ (1 + (2 * (ys.length * k)) ^ k) ^ s.length
  | [], _ => Nat.le_refl 1
  | a :: s, ⟨h1, h2⟩ => by
    show (1 + (2 * sA ys a) ^ k) * pN k ys s ≤ (1 + (2 * (ys.length * k)) ^ k) ^ (s.length + 1)
    rw [pow_succ']
    exact Nat.mul_le_mul
      (Nat.add_le_add_left (pow_le_base (Nat.mul_le_mul_left 2 (sA_le k ys a h1)) k) 1) (pN_le k ys s h2)

theorem cE_le : ∀ (ys : List Nat) (j : Nat), cE ys j ≤ 2 ^ ys.length
  | [], 0 => Nat.le_refl 1
  | [], _ + 1 => Nat.zero_le _
  | _ :: ys, 0 => one_le_pow (Nat.le_succ 1) _
  | _ :: ys, j + 1 => by
    show cE ys (j + 1) + cE ys j ≤ 2 ^ (ys.length + 1)
    have e : 2 ^ (ys.length + 1) = 2 ^ ys.length + 2 ^ ys.length := by
      show 2 ^ ys.length * 2 = _; generalize 2 ^ ys.length = Q; lib_nat
    rw [e]
    exact Nat.add_le_add (cE_le ys (j + 1)) (cE_le ys j)

theorem pE_le (k : Nat) (ys : List Nat) : ∀ e, pE k ys e ≤ (1 + (2 ^ ys.length) ^ k) ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show pE k ys e * (1 + cE ys (pp (k + 1) e) ^ k) ≤ (1 + (2 ^ ys.length) ^ k) ^ e * (1 + (2 ^ ys.length) ^ k)
    exact Nat.mul_le_mul (pE_le k ys e) (Nat.add_le_add_left (pow_le_base (cE_le ys _) k) 1)

theorem pow_le_exp {x : Nat} (hx : 1 ≤ x) (a : Nat) : ∀ b, x ^ a ≤ x ^ (a + b)
  | 0 => Nat.le_refl _
  | b + 1 => by
    show x ^ a ≤ x ^ (a + b) * x
    have h := Nat.mul_le_mul (pow_le_exp hx a b) hx
    rw [Nat.mul_one] at h
    exact h

theorem pow_le_exp' {x : Nat} (hx : 1 ≤ x) {a b : Nat} (h : a ≤ b) : x ^ a ≤ x ^ b := by
  match Nat.le.dest h with
  | ⟨d, hd⟩ => rw [← hd]; exact pow_le_exp hx a d

def Aq (F k : Nat) : Nat := 2 * F * k + 2 ^ F
def Xq (F k : Nat) : Nat := 1 + Aq F k ^ k
/-- the gate norm bound before the wires: 1 + X^(t+E). -/
def G0 (F k t E : Nat) : Nat := 1 + Xq F k ^ (t + E)
/-- the layer norm bound: G0 · 2^Eb. -/
def Bq (F k t E : Nat) : Nat := G0 F k t E * 2 ^ Eb k t E

theorem one_le_X (F k : Nat) : 1 ≤ Xq F k := Nat.le_add_right 1 _

theorem le_X_t (F k t E : Nat) {c : Nat} (hc : c ≤ Aq F k) : (1 + c ^ k) ^ t ≤ Xq F k ^ (t + E) :=
  Nat.le_trans (pow_le_base (Nat.add_le_add_left (pow_le_base hc k) 1) t) (pow_le_exp (one_le_X F k) t E)

theorem le_X_e (F k t E e : Nat) (he : e ≤ E) {c : Nat} (hc : c ≤ Aq F k) : (1 + c ^ k) ^ e ≤ Xq F k ^ (t + E) := by
  have h1 : (1 + c ^ k) ^ e ≤ Xq F k ^ e := pow_le_base (Nat.add_le_add_left (pow_le_base hc k) 1) e
  have h2 : Xq F k ^ e ≤ Xq F k ^ (t + E) :=
    pow_le_exp' (one_le_X F k) (Nat.le_trans he (by rw [Nat.add_comm]; exact Nat.le_add_right E t))
  exact Nat.le_trans h1 h2

theorem fk_le (F k m : Nat) (hm : m ≤ F) : m * k ≤ Aq F k :=
  Nat.le_trans (Nat.mul_le_mul_right k hm)
    (Nat.le_trans (by show F * k ≤ 2 * F * k; exact Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left F (Nat.succ_pos 1)))
      (Nat.le_add_right _ _))

theorem fk2_le (F k m : Nat) (hm : m ≤ F) : 2 * (m * k) ≤ Aq F k := by
  have e : 2 * (m * k) = 2 * m * k := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hm)) (Nat.le_add_right _ _)

theorem twoF_le (F k m : Nat) (hm : m ≤ F) : 2 ^ m ≤ Aq F k :=
  Nat.le_trans (pow_le_exp' (Nat.le_succ 1) hm) (Nat.le_add_left _ _)

/-- **Norm of a gate polynomial in the wire variables.** -/
theorem gateW_norm (F k t E : Nat) (g : LG) (s : List (List Nat)) (hs : s.length = t) (hE : EntT k s)
    (hF : g.2.length ≤ F) (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) : norm (gatePolW k g s) ≤ G0 F k t E := by
  have hl : (rangeFrom 0 g.2.length).length ≤ F := by rw [len_rangeFrom]; exact hF
  match g with
  | (.andK, ws) =>
    show norm (andRS k (rangeFrom 0 ws.length) s) ≤ _
    rw [norm_andRS]
    have h := pN_le k (rangeFrom 0 ws.length) s hE
    rw [hs] at h
    exact Nat.le_trans h (Nat.le_trans (le_X_t F k t E (fk2_le F k _ hl)) (Nat.le_add_left _ 1))
  | (.orK, ws) =>
    show norm (orRS k (rangeFrom 0 ws.length) s) ≤ _
    rw [norm_orRS]
    have h := pR_le k (rangeFrom 0 ws.length) s hE
    rw [hs] at h
    exact Nat.add_le_add_left (Nat.le_trans h (le_X_t F k t E (fk_le F k _ hl))) 1
  | (.passK, ws) =>
    match ws with
    | [] => exact Nat.zero_le _
    | _ :: _ => exact Nat.le_add_right 1 _
  | (.modK p e, ws) =>
    show norm (modPeI k e (rangeFrom 0 ws.length)) ≤ _
    rw [norm_modPeI]
    exact Nat.add_le_add_left (Nat.le_trans (pE_le k _ e) (le_X_e F k t E e (he p e rfl) (twoF_le F k _ hl))) 1

/-- degree of a gate polynomial in the wire variables. -/
theorem gateW_deg (k t E : Nat) (g : LG) (s : List (List Nat)) (hs : s.length = t)
    (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) : degLe (Eb k t E) (gatePolW k g s) := by
  match g with
  | (.andK, ws) =>
    show degLe _ (andRS k (rangeFrom 0 ws.length) s)
    have h := degLe_andRS k (rangeFrom 0 ws.length) s
    rw [hs] at h
    exact degLe_mono (le_Eb1 k t E) _ h
  | (.orK, ws) =>
    show degLe _ (orRS k (rangeFrom 0 ws.length) s)
    have h := degLe_orRS k (rangeFrom 0 ws.length) s
    rw [hs] at h
    exact degLe_mono (le_Eb1 k t E) _ h
  | (.passK, ws) =>
    match ws with
    | [] => trivial
    | _ :: _ => exact degLe_mono (le_Eb3 k t E) _ (degLe_varI 0)
  | (.modK p e, ws) =>
    show degLe _ (modPeI k e (rangeFrom 0 ws.length))
    exact degLe_mono (Nat.le_trans (dE_mono k (he p e rfl)) (le_Eb2 k t E)) _ (degLe_modPeI k e _)

/-- **Norm of a gate polynomial over the layer below.** -/
theorem gate_norm (F k t E : Nat) (g : LG) (s : List (List Nat)) (hs : s.length = t) (hE : EntT k s)
    (hF : g.2.length ≤ F) (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) : norm (gatePol k g s) ≤ Bq F k t E :=
  Nat.le_trans (norm_wireQ g.2 _ (gateW_deg k t E g s hs he))
    (Nat.mul_le_mul_right _ (gateW_norm F k t E g s hs hE hF he))

theorem gQ_norm (F k t E : Nat) (gs : List LG) (s : List (List Nat)) (hs : s.length = t) (hE : EntT k s)
    (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ F ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E) (i : Nat) :
    norm (gQ k gs s i) ≤ Bq F k t E := by
  unfold gQ
  cases h : nthL gs i with
  | some g => exact gate_norm F k t E g s hs hE (hg i g h).1 (hg i g h).2
  | none => exact Nat.zero_le _

theorem one_le_Bq (F k t E : Nat) : 1 ≤ Bq F k t E :=
  Nat.mul_le_mul (Nat.le_add_right 1 _) (one_le_pow (Nat.le_succ 1) _)

/-- **BdOK for one layer** with the bounds (Eb, Bq). -/
theorem layer_bd (F k t E : Nat) (gs : List LG) (s : List (List Nat)) (hs : s.length = t) (hE : EntT k s)
    (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ F ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E) :
    1 ≤ Bq F k t E ∧ ∀ i, degLe (Eb k t E) (gQ k gs s i) ∧ norm (gQ k gs s i) ≤ Bq F k t E :=
  ⟨one_le_Bq F k t E, fun i => ⟨gQ_deg k t E gs s hs (fun i g h => (hg i g h).2) i, gQ_norm F k t E gs s hs hE hg i⟩⟩

end LibAccLayerNorm

#print axioms LibAccLayerNorm.ent_vec
#print axioms LibAccLayerNorm.ent_tup
#print axioms LibAccLayerNorm.sA_le
#print axioms LibAccLayerNorm.pR_le
#print axioms LibAccLayerNorm.pN_le
#print axioms LibAccLayerNorm.cE_le
#print axioms LibAccLayerNorm.pE_le
#print axioms LibAccLayerNorm.pow_le_exp'
#print axioms LibAccLayerNorm.le_X_e
#print axioms LibAccLayerNorm.fk_le
#print axioms LibAccLayerNorm.gateW_norm
#print axioms LibAccLayerNorm.gateW_deg
#print axioms LibAccLayerNorm.gate_norm
#print axioms LibAccLayerNorm.gQ_norm
#print axioms LibAccLayerNorm.layer_bd

#print axioms LibAccLayerNorm.hd_le
#print axioms LibAccLayerNorm.ent_tl
#print axioms LibAccLayerNorm.pow_succ'
#print axioms LibAccLayerNorm.pow_le_exp
#print axioms LibAccLayerNorm.one_le_X
#print axioms LibAccLayerNorm.le_X_t
#print axioms LibAccLayerNorm.fk2_le
#print axioms LibAccLayerNorm.twoF_le
#print axioms LibAccLayerNorm.one_le_Bq
