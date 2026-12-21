/-
  lib/acc/AccMagSymWt.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, q4 conclusion for all n): the weighted
  construction. A depth-2 circuit whose top gate reads only the counts c_i(x) = #{j ∈ S_i : x_j} of its m bottom gates
  (MOD_p∘MOD_q, any symmetric bottom gates, any top gate) has a SYM∘AND circuit made of single-variable AND terms: every
  variable of S_i repeated W^(i−1) times, W > max |S_i|. Its value is p(x) = Σ_i W^(i−1)·c_i(x), whose base-W digits are
  the counts, so the top function can read them back.
    enc, dec, dec_enc      base-W digits (ModN.md_unique; no core % lemmas)
    terms, tcount_terms    the term list and p(x) = enc W (counts x Ss)
    terms_len              size = enc W (|S_1|, …, |S_m|) = Σ_i |S_i|·W^(i−1)
    sym_wt                 f x = g (counts x Ss), every |S_i| < W  ⇒  f x = h (tcount x (terms W Ss)) with h = g ∘ dec
  For fixed m the size is polynomial in n (W = n + 1: ≤ (n+1)^m); for growing m it is exponential in m.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.Semi

namespace LibAccMagSymWt
open LibMod

def enc (W : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => W * enc W as + a

def dec (W : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => md W v :: dec W k (dv W v)

def AllLt (W : Nat) : List Nat → Prop
  | [] => True
  | a :: as => a < W ∧ AllLt W as

def len : List Nat → Nat
  | [] => 0
  | _ :: as => len as + 1

/-- **Base-W digits come back.** -/
theorem dec_enc (W : Nat) : ∀ as : List Nat, AllLt W as → dec W (len as) (enc W as) = as
  | [], _ => rfl
  | a :: as, h => by
    have u := md_unique h.1 (rfl : enc W (a :: as) = W * enc W as + a)
    show md W (enc W (a :: as)) :: dec W (len as) (dv W (enc W (a :: as))) = a :: as
    rw [u.1, u.2, dec_enc W as h.2]

/-- how many listed variables are true. -/
def tcount (x : Nat → Bool) : List Nat → Nat
  | [] => 0
  | j :: L => tcount x L + (if x j = true then 1 else 0)

def app : List Nat → List Nat → List Nat
  | [], M => M
  | a :: L, M => a :: app L M

def rep (L : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => app L (rep L k)

theorem tcount_app (x : Nat → Bool) : ∀ L M, tcount x (app L M) = tcount x L + tcount x M
  | [], M => (Nat.zero_add _).symm
  | j :: L, M => by
    show tcount x (app L M) + _ = (tcount x L + _) + tcount x M
    rw [tcount_app x L M]
    generalize tcount x L = a; generalize tcount x M = b; generalize (if x j = true then 1 else 0) = c
    lib_nat

theorem tcount_rep (x : Nat → Bool) (L : List Nat) : ∀ k, tcount x (rep L k) = k * tcount x L
  | 0 => (Nat.zero_mul _).symm
  | k + 1 => by
    show tcount x (app L (rep L k)) = (k + 1) * tcount x L
    rw [tcount_app, tcount_rep x L k, Nat.succ_mul, Nat.add_comm]

/-- the term list: S_1, then W copies of the rest. -/
def terms (W : Nat) : List (List Nat) → List Nat
  | [] => []
  | S :: Ss => app S (rep (terms W Ss) W)

/-- the counts of the bottom gates. -/
def counts (x : Nat → Bool) : List (List Nat) → List Nat
  | [] => []
  | S :: Ss => tcount x S :: counts x Ss

/-- **p(x) is the base-W number with digits the counts.** -/
theorem tcount_terms (W : Nat) (x : Nat → Bool) : ∀ Ss, tcount x (terms W Ss) = enc W (counts x Ss)
  | [] => rfl
  | S :: Ss => by
    show tcount x (app S (rep (terms W Ss) W)) = W * enc W (counts x Ss) + tcount x S
    rw [tcount_app, tcount_rep, tcount_terms W x Ss, Nat.add_comm]

theorem llen_app : ∀ L M : List Nat, len (app L M) = len L + len M
  | [], M => (Nat.zero_add _).symm
  | _ :: L, M => by
    show len (app L M) + 1 = len L + 1 + len M
    rw [llen_app L M]; generalize len L = a; generalize len M = b; lib_nat

theorem llen_rep (L : List Nat) : ∀ k, len (rep L k) = k * len L
  | 0 => (Nat.zero_mul _).symm
  | k + 1 => by
    show len (app L (rep L k)) = (k + 1) * len L
    rw [llen_app, llen_rep L k, Nat.succ_mul, Nat.add_comm]

def lens : List (List Nat) → List Nat
  | [] => []
  | S :: Ss => len S :: lens Ss

/-- **The size: Σ_i |S_i|·W^(i−1).** -/
theorem terms_len (W : Nat) : ∀ Ss, len (terms W Ss) = enc W (lens Ss)
  | [] => rfl
  | S :: Ss => by
    show len (app S (rep (terms W Ss) W)) = W * enc W (lens Ss) + len S
    rw [llen_app, llen_rep, terms_len W Ss, Nat.add_comm]

theorem tcount_le (x : Nat → Bool) : ∀ L, tcount x L ≤ len L
  | [] => Nat.le_refl 0
  | j :: L => Nat.add_le_add (tcount_le x L) (by
      cases x j with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1)

def SmallS (W : Nat) : List (List Nat) → Prop
  | [] => True
  | S :: Ss => len S < W ∧ SmallS W Ss

theorem counts_lt (W : Nat) (x : Nat → Bool) : ∀ Ss, SmallS W Ss → AllLt W (counts x Ss)
  | [], _ => trivial
  | S :: Ss, h => ⟨Nat.lt_of_le_of_lt (tcount_le x S) h.1, counts_lt W x Ss h.2⟩

def lenL : List (List Nat) → Nat
  | [] => 0
  | _ :: as => lenL as + 1

theorem counts_len (x : Nat → Bool) : ∀ Ss, len (counts x Ss) = lenL Ss
  | [] => rfl
  | _ :: Ss => congrArg (· + 1) (counts_len x Ss)

/-- **The weighted SYM∘AND circuit computes every function of the bottom counts.** -/
theorem sym_wt (W : Nat) (Ss : List (List Nat)) (hS : SmallS W Ss) (g : List Nat → Bool) (f : (Nat → Bool) → Bool)
    (hf : ∀ x, f x = g (counts x Ss)) :
    ∀ x, f x = g (dec W (lenL Ss) (tcount x (terms W Ss))) := by
  intro x
  rw [hf x, tcount_terms, ← counts_len x Ss, dec_enc W (counts x Ss) (counts_lt W x Ss hS)]

end LibAccMagSymWt

#print axioms LibAccMagSymWt.dec_enc
#print axioms LibAccMagSymWt.tcount_app
#print axioms LibAccMagSymWt.tcount_rep
#print axioms LibAccMagSymWt.tcount_terms
#print axioms LibAccMagSymWt.llen_app
#print axioms LibAccMagSymWt.llen_rep
#print axioms LibAccMagSymWt.terms_len
#print axioms LibAccMagSymWt.tcount_le
#print axioms LibAccMagSymWt.counts_lt
#print axioms LibAccMagSymWt.counts_len
#print axioms LibAccMagSymWt.sym_wt
