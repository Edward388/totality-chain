/-
  lib/acc/AccMagGoodWD.lean — T46 shared library, P vs NP cell 5' (S5, window 5's InAccD size by encoding length):
  GoodW measured by encoding length. encAP (AccEncLenA) is a copy of Found.Pnp821.encA.
    sz_enc, szL_enc     szA f + |r| ≤ |encAP f r| (the encoding is at least as long as the gate count)
    LBaccD              no depth ≤ d, moduli ≤ M formula with |encA f []| ≤ s computes L
    lbD_of_lb           LBacc (gate count) ⇒ LBaccD (encoding length)
    GoodWD, goodwD_of_goodw   the encoding-length GoodW follows from GoodW of AccMagGoodW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagGoodW
import lib.acc.AccEncLenA

namespace LibAccMagGoodWD
open Found.Pnp815 LibAccMagLocal LibAccMagGoodW LibAccEncLenA LibAccModelTr

theorem add_le_succ2 (a b c : Nat) (h : a + b ≤ c) : a + 1 + b ≤ c + 2 := by
  have e : a + 1 + b = (a + b) + 1 := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.succ_le_succ h) (Nat.le_succ _)

mutual
theorem sz_enc : ∀ (f : AF) (r : List Bool), szA f + r.length ≤ (encAP f r).length
  | .var i, r => by
    show 0 + r.length ≤ (unAP i r).length + 1 + 1
    rw [len_unAP, Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_left _ (i + 1)) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | .neg f, r => by
    show szA f + 1 + r.length ≤ (encAP f r).length + 1 + 1
    exact add_le_succ2 _ _ _ (sz_enc f r)
  | .andG l, r => by
    show szL l + 1 + r.length ≤ (encALP l r).length + 1 + 1 + 1
    exact Nat.le_trans (add_le_succ2 _ _ _ (szL_enc l r)) (Nat.le_succ _)
  | .orG l, r => by
    show szL l + 1 + r.length ≤ (encALP l r).length + 1 + 1 + 1
    exact Nat.le_trans (add_le_succ2 _ _ _ (szL_enc l r)) (Nat.le_succ _)
  | .modG m l, r => by
    show szL l + 1 + r.length ≤ (unAP m (encALP l r)).length + 1 + 1
    rw [len_unAP]
    exact add_le_succ2 _ _ _ (Nat.le_trans (szL_enc l r) (Nat.le_add_left _ (m + 1)))
theorem szL_enc : ∀ (l : AFL) (r : List Bool), szL l + r.length ≤ (encALP l r).length
  | .nil, r => by
    show 0 + r.length ≤ r.length + 1
    rw [Nat.zero_add]; exact Nat.le_succ _
  | .cons f l, r => by
    show szA f + szL l + r.length ≤ (encAP f (encALP l r)).length + 1
    have h1 := sz_enc f (encALP l r)
    have h2 := szL_enc l r
    have e : szA f + szL l + r.length = szA f + (szL l + r.length) := by
      generalize szA f = a; generalize szL l = b; generalize r.length = c; lib_nat
    rw [e]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left h2 _) h1) (Nat.le_succ _)
end

/-- **The gate count is at most the encoding length.** -/
theorem sz_le_enc (f : AF) : szA f ≤ (encAP f []).length := by
  have h := sz_enc f []
  exact h

def LBaccD (d M : Nat) (L : (Nat → Bool) → Bool) (s : Nat) : Prop :=
  ∀ f : AF, dpA f ≤ d → ModLe M f → (encAP f []).length ≤ s → ∃ x, evA x f ≠ L x

theorem lbD_of_lb (d M : Nat) (L : (Nat → Bool) → Bool) (s : Nat) (h : LBacc d M L s) : LBaccD d M L s :=
  fun f hd hm hs => h f hd hm (Nat.le_trans (sz_le_enc f) hs)

def GoodWD (c d M a b n0 : Nat) : Prop :=
  ∀ n, n0 ≤ n → ∀ s, s ^ b ≤ (2 ^ n) ^ (b + a) → LBaccD d M (Mc c n) s

/-- **GoodW (gate count) gives GoodWD (encoding length).** -/
theorem goodwD_of_goodw (c d M a b n0 : Nat) (h : GoodW c d M a b n0) : GoodWD c d M a b n0 :=
  fun n hn s hs => lbD_of_lb d M _ s (h n hn s hs)

end LibAccMagGoodWD

#print axioms LibAccMagGoodWD.add_le_succ2
#print axioms LibAccMagGoodWD.sz_enc
#print axioms LibAccMagGoodWD.szL_enc
#print axioms LibAccMagGoodWD.sz_le_enc
#print axioms LibAccMagGoodWD.lbD_of_lb
#print axioms LibAccMagGoodWD.goodwD_of_goodw
