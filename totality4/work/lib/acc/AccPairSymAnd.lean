/-
  lib/acc/AccPairSymAnd.lean — T46 shared library, P vs NP cell 5' (round 502, block pairs for SYM_m o AND, the form
  of window 5's chain 3: the top reads the integer combination of ANDs mod m). Literal ANDs u < U (positive support
  P u, negative support Q u over n inputs), top T of (sum_u c u * [AND_u]) mod m (CSA). An AND touches block b if
  one of its literals lies in block b. Each block pair of fkM needs an AND touching both blocks (pair_symand), so
  k*k <= k + sum_u t_u^2 with t_u the blocks AND u touches (dep_symand_fk).
    andL, touchL, CSA, andL_agree, touchL_off, pair_symand, dep_symand_fk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAnd
namespace LibAccPairSymAnd
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_true anyT_false ipB)
open LibAccPairCount (pair_count)
open LibAccPairModM (embM blkM fkM fk_embM)
open LibAccPairModM3 (emb_diffA emb_diffB)
open LibAccPairAbs (pair_abs)

/-- AND of the literals: x j for P j, not x j for Q j (j < n). -/
def andL (P Q : Nat → Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => andL P Q x j && (!P j || x j) && (!Q j || !x j)

def touchL (m n : Nat) (P Q : Nat → Bool) (c : Nat) : Bool := anyT (fun j => (P j || Q j) && blkM m c j) n

def CSA (m n U : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun u => cf u * md m (ind (andL (P u) (Q u) x n))) U))

theorem andL_agree (P Q : Nat → Bool) (x x' : Nat → Bool) :
    ∀ n, (∀ j, j < n → x j ≠ x' j → (P j || Q j) = false) → andL P Q x n = andL P Q x' n
  | 0, _ => rfl
  | n + 1, h => by
    show (andL P Q x n && (!P n || x n) && (!Q n || !x n)) = (andL P Q x' n && (!P n || x' n) && (!Q n || !x' n))
    rw [andL_agree P Q x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hx : x n <;> cases hx' : x' n
    · rfl
    · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
      cases hp : P n <;> cases hq : Q n <;> rw [hp, hq] at z <;> first | rfl | exact Bool.noConfusion z
    · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
      cases hp : P n <;> cases hq : Q n <;> rw [hp, hq] at z <;> first | rfl | exact Bool.noConfusion z
    · rfl

theorem touchL_off (m n : Nat) (P Q : Nat → Bool) (c : Nat) (ht : touchL m n P Q c = false) (j : Nat) (hj : j < n)
    (hb : blkM m c j = true) : (P j || Q j) = false := by
  have p := anyT_false _ n ht j hj
  cases hs : (P j || Q j)
  · rfl
  · rw [hs, hb] at p; exact Bool.noConfusion p

/-- **SYM_m o AND: each block pair needs an AND touching both blocks.** -/
theorem pair_symand (m : Nat) (hpos : 0 < m) (n U : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, CSA m n U P Q cf T (embM m b c y z) = ipB y z m) :
    ∃ u, u < U ∧ touchL m n (P u) (Q u) b = true ∧ touchL m n (P u) (Q u) c = true := by
  cases hk : anyT (fun u => touchL m n (P u) (Q u) b && touchL m n (P u) (Q u) c) U
  · exfalso
    have no2 := anyT_false _ U hk
    exact pair_abs m hpos U (fun u x => ind (andL (P u) (Q u) x n)) (fun u v => cf u * v) T b c
      (fun u => !touchL m n (P u) (Q u) c)
      (fun u _ ha w z z' => by
        cases e : touchL m n (P u) (Q u) c
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off m n (P u) (Q u) c e j hj (emb_diffA m b c w z z' j hne))]
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun u hu ha w w' z => by
        have hcu : touchL m n (P u) (Q u) c = true := by
          cases e : touchL m n (P u) (Q u) c
          · rw [e] at ha; exact Bool.noConfusion ha
          · rfl
        have w2 := no2 u hu
        rw [hcu, Bool.and_true] at w2
        rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off m n (P u) (Q u) b w2 j hj (emb_diffB m b c w w' z j hne))])
      hc
  · obtain ⟨u, hu, hb2⟩ := anyT_true _ U hk
    refine ⟨u, hu, ?_, ?_⟩
    · cases e : touchL m n (P u) (Q u) b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : touchL m n (P u) (Q u) c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **SYM_m o AND circuits for fkM.** -/
theorem dep_symand_fk (m : Nat) (hpos : 0 < m) (n U k : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM m x k) :
    k * k ≤ k + gsum (fun u => gsum (fun b => ind (touchL m n (P u) (Q u) b)) k
      * gsum (fun b => ind (touchL m n (P u) (Q u) b)) k) U := by
  apply pair_count k U (fun u b => touchL m n (P u) (Q u) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_symand m hpos n U P Q cf T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨u0, hu, h1, h2⟩ := pair_symand m hpos n U P Q cf T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
    exact ⟨u0, hu, h2, h1⟩

end LibAccPairSymAnd

#print axioms LibAccPairSymAnd.andL_agree
#print axioms LibAccPairSymAnd.touchL_off
#print axioms LibAccPairSymAnd.pair_symand
#print axioms LibAccPairSymAnd.dep_symand_fk
