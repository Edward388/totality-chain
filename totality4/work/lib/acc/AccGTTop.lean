/-
  lib/acc/AccGTTop.lean — T46 shared library, P vs NP cell 5' (round 1644, MixLB route (e1), step 2): removing a top
  MOD_p gate (Grolmusz–Tardos Lemma 3.1–3.2, SIAM J. Comput. 29 (2000), p. 1213). For p = k + 1 prime,
  [v = 0 mod p] = 1 - v^k + p fK k v with an explicit integer fK (fermat_ind, from ASigPrimeExp.fermat_md). A
  depth-2 circuit "MOD_p gate with shift c0 over S bottom gates y_j = h_j(residue mod m of a linear form)" (topC) is
  therefore, for every input, a mod-p sum of (S+1)^k + 1 terms, each a function of the residues of k linear forms
  (circ_sumG: expand v^k by base-(S+1) digits, AccGTPow.pow_expand, and read the product of the k chosen bottom
  gates from the residue list, prL_resL). With AccGTSym.modr_size_exp this gives modp_modm_exp: a MOD_p o MOD_m
  circuit computing MOD_r (r | B'', r not dividing m p^j) on (m + r B'') p^j variables with m^k (m - 1) < m + r B''
  has (D - 1)^L ((S+1)^k + 1) >= D^L (D = cB (m + r B'') m, L = p^j): exponential size; m may be composite.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTPow
import lib.acc.AccGTSym
import lib.ASigPrimeExp
import lib.Derange

namespace LibAccGTTop
open LibMod LibAccGTClust LibAccGTGlue LibAccGTSym LibAccGTPow
open LibAccCoverB (sumN sum_congr)
open LibDerange (ble_true ble_false)

/-- the Fermat quotient: [v = 0 mod p] = 1 - v^k + p fK k v. -/
def fK (k v : Nat) : Int :=
  cond (Nat.beq (md (k + 1) v) 0) ((v ^ (k - 1) * dv (k + 1) v : Nat) : Int) ((dv (k + 1) (v ^ k) : Nat) : Int)


/-- **Fermat's indicator.** -/
theorem fermat_ind (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (v : Nat) :
    (cond (Nat.beq (md (k + 1) v) 0) 1 0 : Int) = 1 - ((v ^ k : Nat) : Int) + ((k + 1 : Nat) : Int) * fK k v := by
  obtain ⟨k', hk'⟩ := LibAccGTExp.ex_pred k hk
  have castAdd : ∀ A B : Nat, ((A + B : Nat) : Int) = (A : Int) + (B : Int) := fun _ _ => rfl
  have castMul : ∀ A B : Nat, ((A * B : Nat) : Int) = (A : Int) * (B : Int) := fun _ _ => rfl
  unfold fK
  cases hb : Nat.beq (md (k + 1) v) 0 with
  | true =>
    have h0 : md (k + 1) v = 0 := Nat.eq_of_beq_eq_true hb
    have hv : v = (k + 1) * dv (k + 1) v := by have e := spec (k + 1) v; rw [h0] at e; exact e
    have e1 : v ^ k = (k + 1) * (v ^ (k - 1) * dv (k + 1) v) := by
      rw [← hk'] at hv ⊢
      show v ^ k' * v = (k' + 1 + 1) * (v ^ k' * dv (k' + 1 + 1) v)
      calc v ^ k' * v = v ^ k' * ((k' + 1 + 1) * dv (k' + 1 + 1) v) := congrArg (fun z => v ^ k' * z) hv
        _ = (k' + 1 + 1) * (v ^ k' * dv (k' + 1 + 1) v) := by
          generalize v ^ k' = A
          generalize dv (k' + 1 + 1) v = d
          lib_nat
    show (1 : Int) = 1 - ((v ^ k : Nat) : Int) + ((k + 1 : Nat) : Int) * ((v ^ (k - 1) * dv (k + 1) v : Nat) : Int)
    rw [e1, castMul (k + 1) (v ^ (k - 1) * dv (k + 1) v)]
    generalize ((k + 1 : Nat) : Int) = P
    generalize ((v ^ (k - 1) * dv (k + 1) v : Nat) : Int) = Q
    exact (show (1:Int) - P * Q + P * Q = 1 by lib_int).symm
  | false =>
    have h0 : md (k + 1) v ≠ 0 := fun e => by rw [e] at hb; exact Bool.noConfusion hb
    have h1 := LibASigPrimeExp.fermat_md hk hp h0
    have e := spec (k + 1) (v ^ k)
    rw [h1] at e
    show (0 : Int) = 1 - ((v ^ k : Nat) : Int) + ((k + 1 : Nat) : Int) * ((dv (k + 1) (v ^ k) : Nat) : Int)
    generalize dv (k + 1) (v ^ k) = q at e ⊢
    rw [e, castAdd, castMul]
    generalize ((k + 1 : Nat) : Int) = P
    generalize ((q : Nat) : Int) = Q
    have one : ((1 : Nat) : Int) = 1 := rfl
    rw [one]
    exact (show (1:Int) - (P * Q + 1) + P * Q = 0 by lib_int).symm

/-- digit q of i in base n. -/
def dg (n i : Nat) : Nat → Nat
  | 0 => md n i
  | q + 1 => dg n (dv n i) q

/-- Π_{q<e} u (dg n i q), largest q first. -/
def prodQ (u : Nat → Nat) (n i : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => u (dg n i e) * prodQ u n i e

theorem prodQ_succ (u : Nat → Nat) (n : Nat) : ∀ e i, prodQ u n i (e + 1) = u (md n i) * prodQ u n (dv n i) e
  | 0, i => rfl
  | e + 1, i => by
    show u (dg n (dv n i) e) * prodQ u n i (e + 1) = u (md n i) * (u (dg n (dv n i) e) * prodQ u n (dv n i) e)
    rw [prodQ_succ u n e i]
    generalize u (dg n (dv n i) e) = A
    generalize u (md n i) = B
    generalize prodQ u n (dv n i) e = C
    lib_nat

theorem prodQ_eq (u : Nat → Nat) (n : Nat) : ∀ e i, prodQ u n i e = prodD u n i e
  | 0, _ => rfl
  | e + 1, i => by
    rw [prodQ_succ, prodQ_eq u n e (dv n i)]; rfl

/-- the value of chosen bottom gate d on residue r (the index S stands for the constant c0). -/
def val (S c0 : Nat) (h : Nat → Nat → Bool) (d r : Nat) : Nat := cond (Nat.blt d S) (bv (h d r)) c0

/-- the product read from a residue list (head = form jj - 1). -/
def prL (S c0 : Nat) (h : Nat → Nat → Bool) (n i : Nat) : Nat → List Nat → Nat
  | 0, _ => 1
  | _ + 1, [] => 1
  | jj + 1, r :: l => val S c0 h (dg n i jj) r * prL S c0 h n i jj l

/-- the forms of term i: form q is that of bottom gate dg (S+1) i q (or zero for the constant). -/
def aT (S t : Nat) (b : Nat → Nat → Nat) (ix : Nat) : Nat → Nat :=
  b (dg (S + 1) (dv t ix) (md t ix))

theorem aT_eq (S t : Nat) (b : Nat → Nat → Nat) (i q : Nat) (hq : q < t) :
    aT S t b (i * t + q) = b (dg (S + 1) i q) := by
  unfold aT
  rw [Nat.mul_comm i t, LibAccBlkSum.blk_dv t i q hq, LibAccBlkSum.blk_md t i q hq]

/-- the bottom values, with the constant c0 at index S. -/
def uB (S c0 m N : Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) (x : Nat → Bool) (j : Nat) : Nat :=
  val S c0 h j (md m (linF (b j) x N))

theorem dg_lt (n : Nat) (hn : 0 < n) : ∀ q i, dg n i q < n
  | 0, i => md_lt hn i
  | q + 1, i => dg_lt n hn q (dv n i)

theorem prL_resL (S c0 m N t : Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) (x : Nat → Bool) (i : Nat) :
    ∀ jj, jj ≤ t → prL S c0 h (S + 1) i jj (resL (aT S t b) m N t i x jj) = prodQ (uB S c0 m N h b x) (S + 1) i jj
  | 0, _ => rfl
  | jj + 1, hj => by
    show val S c0 h (dg (S + 1) i jj) (md m (linF (aT S t b (i * t + jj)) x N)) *
        prL S c0 h (S + 1) i jj (resL (aT S t b) m N t i x jj) =
      uB S c0 m N h b x (dg (S + 1) i jj) * prodQ (uB S c0 m N h b x) (S + 1) i jj
    rw [aT_eq S t b i jj hj, prL_resL S c0 m N t h b x i jj (Nat.le_of_succ_le hj)]; rfl

/-- the terms: products for i < (S+1)^t (with a minus sign), and the constant 1. -/
def gT (S c0 t : Nat) (h : Nat → Nat → Bool) (i : Nat) (l : List Nat) : Int :=
  cond (Nat.blt i ((S + 1) ^ t)) (0 - ((prL S c0 h (S + 1) i t l : Nat) : Int)) 1

theorem sumG_prod (S c0 m N t : Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) (x : Nat → Bool) :
    ∀ M, M ≤ (S + 1) ^ t → sumG (gT S c0 t h) (aT S t b) m N t x M =
      0 - ((sumN (fun i => prodD (uB S c0 m N h b x) (S + 1) i t) M : Nat) : Int)
  | 0, _ => rfl
  | M + 1, hM => by
    show sumG (gT S c0 t h) (aT S t b) m N t x M + gT S c0 t h M (resL (aT S t b) m N t M x t) =
      0 - ((sumN (fun i => prodD (uB S c0 m N h b x) (S + 1) i t) M + prodD (uB S c0 m N h b x) (S + 1) M t : Nat) : Int)
    have castAdd : ∀ A B : Nat, ((A + B : Nat) : Int) = (A : Int) + (B : Int) := fun _ _ => rfl
    rw [sumG_prod S c0 m N t h b x M (Nat.le_of_succ_le hM)]
    unfold gT
    rw [show Nat.blt M ((S + 1) ^ t) = true from ble_true (M + 1) _ hM, prL_resL S c0 m N t h b x M t (Nat.le_refl t), prodQ_eq, castAdd]
    show 0 - ((sumN (fun i => prodD (uB S c0 m N h b x) (S + 1) i t) M : Nat) : Int) +
        (0 - ((prodD (uB S c0 m N h b x) (S + 1) M t : Nat) : Int)) =
      0 - (((sumN (fun i => prodD (uB S c0 m N h b x) (S + 1) i t) M : Nat) : Int) +
        ((prodD (uB S c0 m N h b x) (S + 1) M t : Nat) : Int))
    generalize ((sumN (fun i => prodD (uB S c0 m N h b x) (S + 1) i t) M : Nat) : Int) = A
    generalize ((prodD (uB S c0 m N h b x) (S + 1) M t : Nat) : Int) = B
    lib_int

/-- the depth-2 circuit: a MOD_p gate (shift c0) over S bottom gates h j (residue mod m of form b j). -/
def topC (k S c0 m N : Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) (x : Nat → Bool) : Int :=
  cond (Nat.beq (md (k + 1) (sumN (uB S c0 m N h b x) (S + 1))) 0) 1 0

theorem lt_pow_succ (n t : Nat) : (n + 1) ^ t < (n + 1) ^ t + 1 := Nat.lt_succ_self _

/-- **the top MOD_p gate as a mod-p sum of (S+1)^k + 1 terms.** -/
theorem circ_sumG (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (S c0 m N : Nat) (h : Nat → Nat → Bool)
    (b : Nat → Nat → Nat) (x : Nat → Bool) :
    topC k S c0 m N h b x = sumG (gT S c0 k h) (aT S k b) m N k x ((S + 1) ^ k + 1) +
      ((k + 1 : Nat) : Int) * fK k (sumN (uB S c0 m N h b x) (S + 1)) := by
  unfold topC
  rw [fermat_ind k hk hp]
  show 1 - ((sumN (uB S c0 m N h b x) (S + 1) ^ k : Nat) : Int) + _ =
    sumG (gT S c0 k h) (aT S k b) m N k x ((S + 1) ^ k) +
      gT S c0 k h ((S + 1) ^ k) (resL (aT S k b) m N k ((S + 1) ^ k) x k) + _
  rw [sumG_prod S c0 m N k h b x ((S + 1) ^ k) (Nat.le_refl _), ← pow_expand]
  have e : gT S c0 k h ((S + 1) ^ k) (resL (aT S k b) m N k ((S + 1) ^ k) x k) = 1 := by
    unfold gT
    have hb : Nat.blt ((S + 1) ^ k) ((S + 1) ^ k) = false := ble_false _
    rw [hb]; rfl
  rw [e]
  generalize ((sumN (uB S c0 m N h b x) (S + 1) ^ k : Nat) : Int) = A
  generalize ((k + 1 : Nat) : Int) * fK k (sumN (uB S c0 m N h b x) (S + 1)) = B
  lib_int

/-- **MOD_p o MOD_m circuits need exponential size for MOD_r.** -/
theorem modp_modm_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (S c0 B'' j L r : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (hB : m ^ k * (m - 1) < m + r * B'')
    (h : Nat → Nat → Bool) (b : Nat → Nat → Nat)
    (hf : ∀ x : Nat → Bool, modF r (linF (fun _ => 1) x ((m + r * B'') * L)) =
      topC k S c0 m ((m + r * B'') * L) h b x) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * ((S + 1) ^ k + 1) < LibAccGTBlock.cB (m + r * B'') m ^ L) :=
  modr_size_exp k hp hk m hm k ((S + 1) ^ k + 1) B'' j L r hL hr0 hr hB (aT S k b) (gT S c0 k h)
    (fun x => fK k (sumN (uB S c0 m ((m + r * B'') * L) h b x) (S + 1)))
    (fun x => (hf x).trans (circ_sumG k hk hp S c0 m _ h b x))

end LibAccGTTop

#print axioms LibAccGTTop.fermat_ind
#print axioms LibAccGTTop.prodQ_succ
#print axioms LibAccGTTop.prodQ_eq
#print axioms LibAccGTTop.aT_eq
#print axioms LibAccGTTop.dg_lt
#print axioms LibAccGTTop.prL_resL
#print axioms LibAccGTTop.sumG_prod
#print axioms LibAccGTTop.lt_pow_succ
#print axioms LibAccGTTop.circ_sumG
#print axioms LibAccGTTop.modp_modm_exp
