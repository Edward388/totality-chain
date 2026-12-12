/-
  T330 piece 323. found/Pnp323 -- satisfiability of coded layered circuits is as hard as succinct
  tableau satisfiability (route W, circuit side).

  CSP D z: z = enc (1^L1) x with L1 >= 2, and the layered circuit with the code of the rule of the
  padded machine of D (Pnp319 encR), depth 2^L1, width 2^(L1+1) - 1, the pins of x and output
  wires (1, N), (2, N) is satisfiable (Pnp320 CSat). For every z, CSP D z holds exactly when the
  succinct tableau instance SSP D z (Pnp313) holds (csp_iff: Pnp308.ss_iff gives the tableau CNF,
  Pnp316.circ_iff the circuit, Pnp320.csat_code the code). A decider of CSP is a decider of SSP
  (decP_congr), so Pnp313.ss_hard carries over: for some D, no register program decides CSP D
  within S steps when redN A B n + S (2 (B + A n) + 2 + n) <= 2^n for all large n (csp_hard).
  Diagonalization, so it relativizes: an auxiliary result of route W.
    * CSP; three_le, js_ok, csp_iff, decP_congr, csp_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp322

namespace Found.Pnp323

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp43 (rule K)
open Found.Pnp44 (lay)
open Found.Pnp287 (AllIn)
open Found.Pnp292 (RD)
open Found.Pnp294 (MZ DC d0)
open Found.Pnp297 (ones ones_val)
open Found.Pnp308 (SSa ss_iff)
open Found.Pnp309 (kk NN qq hK)
open Found.Pnp312 (redN)
open Found.Pnp313 (SSP DecP ss_hard)
open Found.Pnp316 (circ_iff)
open Found.Pnp319 (encR)
open Found.Pnp320 (CSat csat_code)
open Found.Owf295 (val)

/-- Satisfiability of the coded layered circuit of D at the instance z = enc (1^L1) x. -/
def CSP (D : List Ins) (z : List Bool) : Prop :=
  Exists fun L1 => Exists fun x => z = enc (tr L1) x /\ 2 <= L1 /\
    CSat (encR (rule (MZ D)) (kk D + 1)) (kk D + 1) (val (ones (L1 + 1))) (pow2 L1) [(1, NN D), (2, NN D)]
      (Found.Pnp294.pinAll (lay (MZ D) (d0 D x)) (kk D + 1) (val (ones (L1 + 1))))

theorem three_le : forall L1 : Nat, 2 <= L1 -> 3 <= pow2 (L1 + 1)
  | 0, h => False.elim (Nat.not_succ_le_zero 1 h)
  | 1, h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  | l + 2, _ => by
    have p := Found.Pnp302.pow2_pos (l + 1)
    show 3 <= pow2 (l + 1) + pow2 (l + 1) + (pow2 (l + 1) + pow2 (l + 1))
    exact Nat.le_trans (Nat.le_succ 3) (Nat.add_le_add (Nat.add_le_add p p) (Nat.add_le_add p p))

theorem js_ok (D : List Ins) (L1 : Nat) (h2 : 2 <= L1) : AllIn (val (ones (L1 + 1))) (kk D + 1) [(1, NN D), (2, NN D)] := by
  have hW : 3 <= val (ones (L1 + 1)) + 1 := by
    rw [ones_val]
    exact three_le L1 h2
  have hN : NN D < kk D + 1 := by
    rw [<- hK D]
    exact (Found.Pnp317.js_in D 0).2.1
  exact And.intro (Nat.le_trans (Nat.le_succ 2) hW) (And.intro hN (And.intro hW (And.intro hN True.intro)))

theorem csp_iff (D : List Ins) (z : List Bool) : SSP D z <-> CSP D z := by
  have inner : forall L1 x, 2 <= L1 ->
      (SSa (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x <->
        CSat (encR (rule (MZ D)) (kk D + 1)) (kk D + 1) (val (ones (L1 + 1))) (pow2 L1) [(1, NN D), (2, NN D)]
          (Found.Pnp294.pinAll (lay (MZ D) (d0 D x)) (kk D + 1) (val (ones (L1 + 1))))) := fun L1 x h2 =>
    (ss_iff (rule (MZ D)) (kk D) (MZ D).m (RD (DC D)) (NN D) (qq D) L1 x (lay (MZ D) (d0 D x))
      (fun j b => Found.Pnp306.lay_pin D x j b) (Nat.le_trans (Nat.le_succ 1) h2)).trans
    ((circ_iff (rule (MZ D)) (kk D + 1) (val (ones (L1 + 1))) (pow2 L1) (Nat.zero_lt_succ _) _ (js_ok D L1 h2) _).trans
      (csat_code (rule (MZ D)) (kk D + 1) (val (ones (L1 + 1))) (pow2 L1) _ (js_ok D L1 h2) _).symm)
  apply Iff.intro
  · intro h
    have ⟨L1, x, e, h2, hs⟩ := h
    exact Exists.intro L1 (Exists.intro x (And.intro e (And.intro h2 ((inner L1 x h2).1 hs))))
  · intro h
    have ⟨L1, x, e, h2, hs⟩ := h
    exact Exists.intro L1 (Exists.intro x (And.intro e (And.intro h2 ((inner L1 x h2).2 hs))))

theorem decP_congr (Dss : List Ins) (S : Nat -> Nat) (P Q : List Bool -> Prop) (z : List Bool)
    (hPQ : P z <-> Q z) (h : DecP Dss S P z) : DecP Dss S Q z := by
  have ⟨N, y, h1, h2, h3, h4⟩ := h
  exact Exists.intro N (Exists.intro y (And.intro h1 (And.intro h2 (And.intro h3 (h4.trans hPQ)))))

/-- Coded circuit satisfiability of some D has no register-program decider of the stated speed. -/
theorem csp_hard : Exists fun D : List Ins => Exists fun A : Nat => Exists fun B : Nat =>
    forall (Dss : List Ins) (S : Nat -> Nat), (forall z, DecP Dss S (CSP D) z) ->
      (Exists fun n0 => forall n, n0 <= n -> redN A B n + S ((B + A * n) + (B + A * n) + 2 + n) <= pow2 n) -> False := by
  have ⟨D, A, B, h⟩ := ss_hard
  exact Exists.intro D (Exists.intro A (Exists.intro B (fun Dss S hS hf =>
    h Dss S (fun z => decP_congr Dss S (CSP D) (SSP D) z (csp_iff D z).symm (hS z)) hf)))

end Found.Pnp323

#print axioms Found.Pnp323.three_le
#print axioms Found.Pnp323.js_ok
#print axioms Found.Pnp323.csp_iff
#print axioms Found.Pnp323.decP_congr
#print axioms Found.Pnp323.csp_hard
