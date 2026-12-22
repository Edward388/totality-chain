/-
  lib/acc/AccPairSymAndB.lean — T46 shared library, P vs NP cell 5' (round 507). AccPairSymAnd with the block size B
  apart from the top modulus m (m <= B): a top T((sum_u c_u [AND_u]) mod m) over literal ANDs computing fkM B (blocks
  of B bits) needs, for each block pair, an AND touching both (pair_symandB), so k*k <= k + sum_u t_u^2
  (dep_symandB_fk). For B < m the bound can fail (AccPairNoMod).
    pair_symandB, dep_symandB_fk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSymAnd
import lib.acc.AccPairAbsG
namespace LibAccPairSymAndB
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_true anyT_false ipB)
open LibAccPairCount (pair_count)
open LibAccPairModM (embM blkM fkM fk_embM)
open LibAccPairModM3 (emb_diffA emb_diffB)
open LibAccPairAbsG (pair_absG)
open LibAccPairSymAnd (andL touchL CSA andL_agree touchL_off)
/-- **SYM_m o AND with blocks of B >= m bits: each block pair needs an AND touching both blocks.** -/
theorem pair_symandB (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, CSA m n U P Q cf T (embM B b c y z) = ipB y z B) :
    ∃ u, u < U ∧ touchL B n (P u) (Q u) b = true ∧ touchL B n (P u) (Q u) c = true := by
  cases hk : anyT (fun u => touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c) U
  · exfalso
    have no2 := anyT_false _ U hk
    exact pair_absG m B hpos hmB (embM B b c) U (fun u x => ind (andL (P u) (Q u) x n)) (fun u v => cf u * v) T
      (fun u => !touchL B n (P u) (Q u) c)
      (fun u _ ha w z z' => by
        cases e : touchL B n (P u) (Q u) c
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) c e j hj (emb_diffA B b c w z z' j hne))]
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun u hu ha w w' z => by
        have hcu : touchL B n (P u) (Q u) c = true := by
          cases e : touchL B n (P u) (Q u) c
          · rw [e] at ha; exact Bool.noConfusion ha
          · rfl
        have w2 := no2 u hu
        rw [hcu, Bool.and_true] at w2
        rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) b w2 j hj (emb_diffB B b c w w' z j hne))])
      hc
  · obtain ⟨u, hu, hb2⟩ := anyT_true _ U hk
    refine ⟨u, hu, ?_, ?_⟩
    · cases e : touchL B n (P u) (Q u) b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : touchL B n (P u) (Q u) c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **SYM_m o AND circuits for fkM with blocks of B >= m bits.** -/
theorem dep_symandB_fk (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U k : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k) :
    k * k ≤ k + gsum (fun u => gsum (fun b => ind (touchL B n (P u) (Q u) b)) k
      * gsum (fun b => ind (touchL B n (P u) (Q u) b)) k) U := by
  apply pair_count k U (fun u b => touchL B n (P u) (Q u) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_symandB m B hpos hmB n U P Q cf T b c (fun y z => (hC _).trans (fk_embM B k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨u0, hu, h1, h2⟩ := pair_symandB m B hpos hmB n U P Q cf T c b (fun y z => (hC _).trans (fk_embM B k c b l hbk y z))
    exact ⟨u0, hu, h2, h1⟩

end LibAccPairSymAndB

#print axioms LibAccPairSymAndB.pair_symandB
#print axioms LibAccPairSymAndB.dep_symandB_fk
