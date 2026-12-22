/-
  T330 piece 2361. found/Pnp2361 -- is the register index 13? (cell 3, step (S0'): the input register of a pass).

  The replay verifier keeps the register index r of a pass in unary in register 32. The input of the replayed program
  sits only in register 13 (Pnp59 inpR), so a pass must test r = 13. is13P xY xN (28 instructions): COPY 32 -> 33, 34,
  MVALL 33 -> 32 (puts 32 back), a chain of 13 pops of 34, a last pop (empty: exit xY), CLR 34 and the jump xN.
  chain_run: a chain of k pops of a unary register tr j either empties it early (j < k, at most k steps, exit E) or
  leaves tr j' when j = k + j'. is13_run: with 32 = tr r and 33, 34 empty the run ends at xY when r = 13 and at xN
  otherwise, every register back as it was, within 8 r + 20 steps.
    * beq_lt, beq_gt, split_lt, chain_run, is13P, chainH, bnd_a, bnd_b, bnd_c, is13_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2360
import lib.Semi

namespace Found.Pnp2361

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp70 (run1_pop_cons run1_pop_nil)
open Found.Pnp78 (copyP)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (runs0 jmp_after)
open Found.Pnp2346 (rt)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2349 (clr_after copy_after frag1)

theorem beq_lt : forall (a b : Nat), a < b -> Nat.beq a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => beq_lt a b (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : forall (a b : Nat), b < a -> Nat.beq a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => beq_gt a b (Nat.lt_of_succ_lt_succ h)

theorem split_lt : forall (k r : Nat), r < k \/ Exists fun j => r = k + j
  | 0, r => Or.inr (Exists.intro r (Nat.zero_add r).symm)
  | _ + 1, 0 => Or.inl (Nat.zero_lt_succ _)
  | k + 1, r + 1 =>
    match split_lt k r with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Exists.intro j h) => Or.inr (Exists.intro j (by rw [h]; exact (Nat.succ_add k j).symm))

theorem chain_run (prog : List Ins) (E : Nat) : forall (k P j : Nat) (x : Nat -> List Bool),
    (forall i, i < k -> nthI prog (P + i) = some (.pop 34 E (P + i + 1) (P + i + 1))) -> x 34 = tr j ->
    (j < k -> Exists fun N => Exists fun y => N <= k /\ Runs prog N P x E y /\ y 34 = [] /\
        (forall i, Nat.beq i 34 = false -> y i = x i)) /\
    (forall j', j = k + j' -> Exists fun y => Runs prog k P x (P + k) y /\ y 34 = tr j' /\
        (forall i, Nat.beq i 34 = false -> y i = x i))
  | 0, P, j, x, _, hx => And.intro (fun h => absurd h (Nat.not_lt_zero _))
      (fun j' hj => Exists.intro x (And.intro (Found.Pnp2345.runs0 prog P x)
        (And.intro (by rw [hx, hj, Nat.zero_add]) (fun _ _ => rfl))))
  | k + 1, P, 0, x, H, hx => And.intro
      (fun _ => Exists.intro 1 (Exists.intro x (And.intro (Nat.succ_le_succ (Nat.zero_le k))
        (And.intro (run1_pop_nil prog P 34 E _ _ (H 0 (Nat.zero_lt_succ k)) x hx) (And.intro hx (fun _ _ => rfl))))))
      (fun j' hj => absurd (hj.trans (Nat.succ_add k j')) (fun h => Nat.noConfusion h))
  | k + 1, P, j + 1, x, H, hx => by
    have s0 := run1_pop_cons prog P 34 E _ _ (H 0 (Nat.zero_lt_succ k)) x true (tr j) hx
    have H' : forall i, i < k -> nthI prog (P + 1 + i) = some (.pop 34 E (P + 1 + i + 1) (P + 1 + i + 1)) := by
      intro i hi
      have e : P + 1 + i = P + (i + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [e]
      exact H (i + 1) (Nat.succ_lt_succ hi)
    have IH := chain_run prog E k (P + 1) j (upd x 34 (tr j)) H' (upd_same x 34 (tr j))
    have kp : forall i, Nat.beq i 34 = false -> upd x 34 (tr j) i = x i := fun i h => upd_other x 34 i _ h
    refine And.intro ?_ ?_
    · intro hj
      cases IH.1 (Nat.lt_of_succ_lt_succ hj) with
      | intro N hN =>
      cases hN with
      | intro y hy =>
      refine Exists.intro (1 + N) (Exists.intro y (And.intro ?_ (And.intro (runs_seq _ 1 N _ _ _ _ _ _ s0 hy.2.1)
        (And.intro hy.2.2.1 (fun i h => (hy.2.2.2 i h).trans (kp i h))))))
      rw [Nat.add_comm]
      exact Nat.succ_le_succ hy.1
    · intro j' hj
      have hj2 : j = k + j' := Nat.succ.inj (hj.trans (Nat.succ_add k j'))
      cases IH.2 j' hj2 with
      | intro y hy =>
      have s1 := runs_seq _ 1 k _ _ _ _ _ _ s0 hy.1
      have e : P + 1 + k = P + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [e] at s1
      refine Exists.intro y (And.intro (runs_N _ _ _ _ _ _ _ s1 (Nat.add_comm 1 k)) (And.intro hy.2.1
        (fun i h => (hy.2.2 i h).trans (kp i h))))

def is13P (xY xN : Nat) : List Ins :=
  copyP 32 33 34 ++ ((mvallP 33 32).map (shift 7) ++ ([.pop 34 27 13 13, .pop 34 27 14 14, .pop 34 27 15 15, .pop 34 27 16 16, .pop 34 27 17 17, .pop 34 27 18 18, .pop 34 27 19 19, .pop 34 27 20 20, .pop 34 27 21 21, .pop 34 27 22 22, .pop 34 27 23 23, .pop 34 27 24 24, .pop 34 27 25 25] ++
    [.pop 34 xY 26 26, .pop 34 27 26 26, .jmp xN]))


set_option maxRecDepth 8000 in
theorem chainH (prog : List Ins) (o xY xN : Nat) (hf : Frag prog o (is13P xY xN)) : forall i, i < 13 ->
    nthI prog (o + 12 + i) = some (.pop 34 (o + 27) (o + 12 + i + 1) (o + 12 + i + 1)) := by
  intro i hi
  cases i with
  | zero => exact hf 12 _ rfl
  | succ i =>
    have hi := Nat.lt_of_succ_lt_succ hi
    cases i with
    | zero => exact hf 13 _ rfl
    | succ i =>
      have hi := Nat.lt_of_succ_lt_succ hi
      cases i with
      | zero => exact hf 14 _ rfl
      | succ i =>
        have hi := Nat.lt_of_succ_lt_succ hi
        cases i with
        | zero => exact hf 15 _ rfl
        | succ i =>
          have hi := Nat.lt_of_succ_lt_succ hi
          cases i with
          | zero => exact hf 16 _ rfl
          | succ i =>
            have hi := Nat.lt_of_succ_lt_succ hi
            cases i with
            | zero => exact hf 17 _ rfl
            | succ i =>
              have hi := Nat.lt_of_succ_lt_succ hi
              cases i with
              | zero => exact hf 18 _ rfl
              | succ i =>
                have hi := Nat.lt_of_succ_lt_succ hi
                cases i with
                | zero => exact hf 19 _ rfl
                | succ i =>
                  have hi := Nat.lt_of_succ_lt_succ hi
                  cases i with
                  | zero => exact hf 20 _ rfl
                  | succ i =>
                    have hi := Nat.lt_of_succ_lt_succ hi
                    cases i with
                    | zero => exact hf 21 _ rfl
                    | succ i =>
                      have hi := Nat.lt_of_succ_lt_succ hi
                      cases i with
                      | zero => exact hf 22 _ rfl
                      | succ i =>
                        have hi := Nat.lt_of_succ_lt_succ hi
                        cases i with
                        | zero => exact hf 23 _ rfl
                        | succ i =>
                          have hi := Nat.lt_of_succ_lt_succ hi
                          cases i with
                          | zero => exact hf 24 _ rfl
                          | succ i =>
                            have hi := Nat.lt_of_succ_lt_succ hi
                            exact absurd hi (Nat.not_lt_zero _)

theorem bnd_a (r N : Nat) (h : N <= 13) : 0 + (4 * r + 1) + (3 * r + 1) + N + 1 <= 8 * r + 20 := by
  have e : 8 * r + 20 = (0 + (4 * r + 1) + (3 * r + 1) + 13 + 1) + (r + 4) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) 1) (Nat.le_add_right _ _)

theorem bnd_b (j : Nat) : 0 + (4 * (13 + j) + 1) + (3 * (13 + j) + 1) + 13 + 1 <= 8 * (13 + j) + 20 := by
  have e : 8 * (13 + j) + 20 = (0 + (4 * (13 + j) + 1) + (3 * (13 + j) + 1) + 13 + 1) + (j + 17) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem bnd_c (j : Nat) :
    0 + (4 * (13 + (j + 1)) + 1) + (3 * (13 + (j + 1)) + 1) + 13 + 1 + (j + 1) + 1 <= 8 * (13 + (j + 1)) + 20 := by
  have e : 8 * (13 + (j + 1)) + 20 = (0 + (4 * (13 + (j + 1)) + 1) + (3 * (13 + (j + 1)) + 1) + 13 + 1 + (j + 1) + 1) + 16 := by
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

set_option maxRecDepth 8000 in
theorem is13_run (prog : List Ins) (o xY xN : Nat) (hf : Frag prog o (is13P xY xN)) (r : Nat) (x : Nat -> List Bool)
    (h32 : x 32 = tr r) (h33 : x 33 = []) (h34 : x 34 = []) :
    Exists fun N => N <= 8 * r + 20 /\ Runs prog N o x (o + Found.Pnp70.bsel (Nat.beq r 13) xY xN) x := by
  have hfc : Frag prog o (copyP 32 33 34) := frag_pre prog o _ _ hf
  have hfm : Frag prog (o + 7) (mvallP 33 32) := frag_mid prog o (copyP 32 33 34) (mvallP 33 32) _ hf
  have s1 := copy_after prog 0 o x o x (runs0 prog o x) 32 33 34 hfc rfl rfl rfl
  have a32 : upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34)) 32 = [] := by
    rw [upd_other _ 34 32 _ rfl, upd_other _ 33 32 _ rfl, upd_same]
  have a33 : upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34)) 33 = tr r := by
    rw [upd_other _ 34 33 _ rfl, upd_same, h32, h33, rt]
  have a34 : upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34)) 34 = tr r := by
    rw [upd_same, h32, h34, rt]
  have aK : forall i, Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false ->
      upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34)) i = x i := by
    intro i b2 b3 b4
    rw [upd_other _ 34 i _ b4, upd_other _ 33 i _ b3, upd_other _ 32 i _ b2]
  generalize upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34)) = y1 at s1 a32 a33 a34 aK
  have s2 := mvall_after prog _ o x _ _ s1 33 32 hfm rfl
  rw [a33, a32, h32, tr_len, rt] at s2
  have b32 : upd (upd y1 33 []) 32 (tr r) 32 = tr r := upd_same _ _ _
  have b33 : upd (upd y1 33 []) 32 (tr r) 33 = [] := by rw [upd_other _ 32 33 _ rfl, upd_same]
  have b34 : upd (upd y1 33 []) 32 (tr r) 34 = tr r := by rw [upd_other _ 32 34 _ rfl, upd_other _ 33 34 _ rfl, a34]
  have bK : forall i, Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false ->
      upd (upd y1 33 []) 32 (tr r) i = x i := by
    intro i b2 b3 b4
    rw [upd_other _ 32 i _ b2, upd_other _ 33 i _ b3, aK i b2 b3 b4]
  generalize upd (upd y1 33 []) 32 (tr r) = y2 at s2 b32 b33 b34 bK
  have full : forall y : Nat -> List Bool, y 34 = [] -> (forall i, Nat.beq i 34 = false -> y i = y2 i) ->
      forall i, y i = x i := by
    intro y h4 hy i
    cases c4 : Nat.beq i 34 with
    | true =>
      rw [Nat.eq_of_beq_eq_true c4, h4, h34]
    | false =>
      rw [hy i c4]
      cases c2 : Nat.beq i 32 with
      | true => rw [Nat.eq_of_beq_eq_true c2, b32, h32]
      | false =>
        cases c3 : Nat.beq i 33 with
        | true => rw [Nat.eq_of_beq_eq_true c3, b33, h33]
        | false => exact bK i c2 c3 c4
  have hc := chain_run prog (o + 27) 13 (o + 12) r y2 (chainH prog o xY xN hf) b34
  cases split_lt 13 r with
  | inl hl =>
    cases hc.1 hl with
    | intro N hN =>
    cases hN with
    | intro y hy =>
    have s3 := runs_seq _ _ N _ _ _ _ _ _ s2 hy.2.1
    have s4 := jmp_after prog _ o x _ _ s3 (o + xN) (hf 27 _ rfl)
    rw [beq_lt r 13 hl]
    exact Exists.intro _ (And.intro (bnd_a r N hy.1) (runs_pt prog _ _ x _ _ _ s4 (full y hy.2.2.1 hy.2.2.2)))
  | inr hr =>
    cases hr with
    | intro j hj =>
    subst hj
    cases hc.2 j rfl with
    | intro y hy =>
    have s3 := runs_seq _ _ 13 _ _ _ _ _ _ s2 hy.1
    cases j with
    | zero =>
      have s4 := runs_seq _ _ 1 _ _ _ _ _ _ s3 (run1_pop_nil prog (o + 12 + 13) 34 (o + xY) (o + 26) (o + 26) (hf 25 _ rfl) y hy.2.1)
      exact Exists.intro _ (And.intro (bnd_b 0) (runs_pt prog _ _ x _ _ _ s4 (full y hy.2.1 hy.2.2)))
    | succ j =>
      have s4 := runs_seq _ _ 1 _ _ _ _ _ _ s3
        (run1_pop_cons prog (o + 12 + 13) 34 (o + xY) (o + 26) (o + 26) (hf 25 _ rfl) y true (tr j) hy.2.1)
      have s5 := clr_after prog _ o x _ _ s4 34 (frag1 prog (o + 26) _ (hf 26 _ rfl))
      have s6 := jmp_after prog _ o x _ _ s5 (o + xN) (hf 27 _ rfl)
      have s7 := runs_N _ _ _ _ _ _ _ s6 (show _ = 0 + (4 * (13 + (j + 1)) + 1) + (3 * (13 + (j + 1)) + 1) + 13 + 1 + (j + 1) + 1 by
        rw [upd_same, tr_len])
      have bq : Nat.beq (13 + (j + 1)) 13 = false :=
        beq_gt (13 + (j + 1)) 13 (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) 13)
      rw [bq]
      refine Exists.intro _ (And.intro (bnd_c j) (runs_pt prog _ _ x _ _ _ s7 (full _ (upd_same _ _ _) ?_)))
      intro i h
      rw [upd_other _ 34 i _ h, upd_other _ 34 i _ h]
      exact hy.2.2 i h

end Found.Pnp2361
#print axioms Found.Pnp2361.beq_lt
#print axioms Found.Pnp2361.beq_gt
#print axioms Found.Pnp2361.split_lt
#print axioms Found.Pnp2361.chain_run
#print axioms Found.Pnp2361.is13P
#print axioms Found.Pnp2361.chainH
#print axioms Found.Pnp2361.bnd_a
#print axioms Found.Pnp2361.bnd_b
#print axioms Found.Pnp2361.bnd_c
#print axioms Found.Pnp2361.is13_run
