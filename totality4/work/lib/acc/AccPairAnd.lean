/-
  lib/acc/AccPairAnd.lean — T46 shared library, P vs NP cell 5' (round 499, block pairs for MOD_m o AND). Bottom AND
  gates u < U with supports S u (over n inputs), middle MOD_m gates g with weights a g u on the AND outputs and output
  maps h g, top T of the sum mod m (C2A). A middle gate reaches block b if some AND with nonzero weight mod m reads an
  input of block b (reachA). A gate not reaching c ignores block c (oneA_and), one not reaching b ignores block b;
  with AccPairAbs.pair_abs each block pair of fkM needs a middle gate reaching both (pair_and), so
  k*k <= k + sum_g R_g^2 (dep2_and_fk).
    andV, touchA, reachA, gA, C2A, andV_agree, touch_off, oneA_and, oneB_and, pair_and, dep2_and_fk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairLayers
namespace LibAccPairAnd
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_true anyT_false ipB)
open LibAccPairCount (pair_count)
open LibAccPairModM (embM blkM fkM fk_embM)
open LibAccPairModM3 (nzM emb_diffA emb_diffB gsum_md term_zero nz_false)
open LibAccPairAbs (pair_abs)

/-- AND of the inputs j < n with S j. -/
def andV (S : Nat → Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => andV S x j && (!S j || x j)

def touchA (m n : Nat) (S : Nat → Bool) (c : Nat) : Bool := anyT (fun j => S j && blkM m c j) n

def reachA (m n U : Nat) (S : Nat → Nat → Bool) (a : Nat → Nat → Nat) (g c : Nat) : Bool :=
  anyT (fun u => nzM m (a g u) && touchA m n (S u) c) U

def gA (n U : Nat) (S : Nat → Nat → Bool) (a : Nat → Nat → Nat) (g : Nat) (x : Nat → Bool) : Nat :=
  gsum (fun u => a g u * ind (andV (S u) x n)) U

def C2A (m n U r : Nat) (S : Nat → Nat → Bool) (a h : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun g => h g (md m (gA n U S a g x))) r))

theorem andV_agree (S : Nat → Bool) (x x' : Nat → Bool) :
    ∀ n, (∀ j, j < n → x j ≠ x' j → S j = false) → andV S x n = andV S x' n
  | 0, _ => rfl
  | n + 1, h => by
    show (andV S x n && (!S n || x n)) = (andV S x' n && (!S n || x' n))
    rw [andV_agree S x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hs : S n
    · rfl
    · have e : x n = x' n := by
        cases hx : x n <;> cases hx' : x' n
        · rfl
        · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
          rw [hs] at z; exact Bool.noConfusion z
        · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
          rw [hs] at z; exact Bool.noConfusion z
        · rfl
      rw [e]

theorem touch_off (m n : Nat) (S : Nat → Bool) (c : Nat) (ht : touchA m n S c = false) (j : Nat) (hj : j < n)
    (hb : blkM m c j = true) : S j = false := by
  have p := anyT_false _ n ht j hj
  cases hs : S j
  · rfl
  · rw [hs, hb] at p; exact Bool.noConfusion p

theorem oneA_and (m : Nat) (hpos : 0 < m) (n U : Nat) (S : Nat → Nat → Bool) (a : Nat → Nat → Nat) (g b c : Nat)
    (hr : reachA m n U S a g c = false) (w z z' : Nat → Bool) :
    md m (gA n U S a g (embM m b c w z)) = md m (gA n U S a g (embM m b c w z')) := by
  apply gsum_md m hpos _ _ U
  intro u hu
  have p := anyT_false _ U hr u hu
  cases hz : nzM m (a g u)
  · exact term_zero m hpos _ _ _ (nz_false m hz)
  · rw [hz, Bool.true_and] at p
    rw [andV_agree (S u) _ _ n (fun j hj hne => touch_off m n (S u) c p j hj (emb_diffA m b c w z z' j hne))]

theorem oneB_and (m : Nat) (hpos : 0 < m) (n U : Nat) (S : Nat → Nat → Bool) (a : Nat → Nat → Nat) (g b c : Nat)
    (hr : reachA m n U S a g b = false) (w w' z : Nat → Bool) :
    md m (gA n U S a g (embM m b c w z)) = md m (gA n U S a g (embM m b c w' z)) := by
  apply gsum_md m hpos _ _ U
  intro u hu
  have p := anyT_false _ U hr u hu
  cases hz : nzM m (a g u)
  · exact term_zero m hpos _ _ _ (nz_false m hz)
  · rw [hz, Bool.true_and] at p
    rw [andV_agree (S u) _ _ n (fun j hj hne => touch_off m n (S u) b p j hj (emb_diffB m b c w w' z j hne))]

/-- **MOD_m o AND: each block pair needs a middle gate reaching both blocks.** -/
theorem pair_and (m : Nat) (hpos : 0 < m) (n U r : Nat) (S : Nat → Nat → Bool) (a h : Nat → Nat → Nat)
    (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, C2A m n U r S a h T (embM m b c y z) = ipB y z m) :
    ∃ g, g < r ∧ reachA m n U S a g b = true ∧ reachA m n U S a g c = true := by
  cases hk : anyT (fun g => reachA m n U S a g b && reachA m n U S a g c) r
  · exfalso
    have no2 := anyT_false _ r hk
    exact pair_abs m hpos r (fun g x => gA n U S a g x) h T b c (fun g => !reachA m n U S a g c)
      (fun g _ ha w z z' => by
        cases e : reachA m n U S a g c
        · exact oneA_and m hpos n U S a g b c e w z z'
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun g hg ha w w' z => by
        have hcg : reachA m n U S a g c = true := by
          cases e : reachA m n U S a g c
          · rw [e] at ha; exact Bool.noConfusion ha
          · rfl
        have w2 := no2 g hg
        rw [hcg, Bool.and_true] at w2
        exact oneB_and m hpos n U S a g b c w2 w w' z)
      hc
  · obtain ⟨g, hg, hb2⟩ := anyT_true _ r hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases e : reachA m n U S a g b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : reachA m n U S a g c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **Depth-2 MOD_m o AND circuits for fkM.** -/
theorem dep2_and_fk (m : Nat) (hpos : 0 < m) (n U r k : Nat) (S : Nat → Nat → Bool) (a h : Nat → Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, C2A m n U r S a h T x = fkM m x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (reachA m n U S a g b)) k
      * gsum (fun b => ind (reachA m n U S a g b)) k) r := by
  apply pair_count k r (fun g b => reachA m n U S a g b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_and m hpos n U r S a h T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_and m hpos n U r S a h T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
    exact ⟨g0, hg, h2, h1⟩

end LibAccPairAnd

#print axioms LibAccPairAnd.andV_agree
#print axioms LibAccPairAnd.touch_off
#print axioms LibAccPairAnd.oneA_and
#print axioms LibAccPairAnd.oneB_and
#print axioms LibAccPairAnd.pair_and
#print axioms LibAccPairAnd.dep2_and_fk
