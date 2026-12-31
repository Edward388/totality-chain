/-
  T330 piece 3412. found/Pnp3412 -- chain 3, step 18t-11h-20x(b4c-1): the value bound of the index search.
  The index term idxT k ps runs a list recursion whose accumulator on a suffix tl is idxOf k tl (acc_idx), at most the
  length of tl. If k, the entries of ps and the length of ps are at most M, 6M + 2 and 8 are at most W, and k and ps
  have value bound W, every value met is at most W (vb_idxT0).
    * acc_idx, steps_idx, vb_idxT0.
  CIC dependence: none.
-/
import found.Pnp3411
import found.Pnp3388
namespace Found.Pnp3412
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (beqT)
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB)
open Found.Pnp3304 (wk3 agree_wk3)
open Found.Pnp3334 (idxT)
open LibAccPrimeList (idxOf)

variable {G : List Ty}

theorem acc_idx (k : Tm G .nat) (r : Env G) (l : List Nat) :
    lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) l = idxOf (den k r) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show bite (0 : Nat) (Nat.succ (lrec (0 : Nat) _ l)) (den (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z)))
      (Env.cons (lrec (0 : Nat) _ l) (Env.cons b (Env.cons l r)))) = _
    rw [Found.Pnp2986.den_beq, den_ren k _ r _ (agree_wk3 (a := .nat) (b := .nat) (c := .list .nat) r _ b l)]
    refine (congrArg (fun A : Nat => bite (0 : Nat) (Nat.succ A) (Nat.beq (den k r) b)) ih).trans ?_
    show _ = (match Nat.beq (den k r) b with | true => 0 | false => idxOf (den k r) l + 1)
    show bite (0 : Nat) (Nat.succ (idxOf (den k r) l)) (Nat.beq (den k r) b) = _
    cases Nat.beq (den k r) b <;> rfl

theorem steps_idx (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (k : Tm G .nat) (r : Env G) (hk : VB W k r)
    (hkM : Nat.le (den k r) M) : forall l : List Nat, (forall y, List.Mem y l -> y <= M) -> l.length <= M ->
      lrec True (fun x tl q => q /\ VB W (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z)))
        (Env.cons (lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) tl) (Env.cons x (Env.cons tl r)))) l
  | [], _, _ => True.intro
  | x :: tl, hy, hl => by
    have hlt : tl.length <= M := Nat.le_trans (Nat.le_succ _) hl
    refine ⟨steps_idx W M h8 hM k r hk hkM tl (fun y h => hy y (List.Mem.tail x h)) hlt, ?_⟩
    have hA : lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) tl <= M := by
      exact Nat.le_trans (Nat.le_of_eq (acc_idx k r tl)) (Nat.le_trans (Found.Pnp3388.idx_le _ tl) hlt)
    have hA1 : Nat.succ (lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) tl) <= M := by
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_of_eq (acc_idx k r tl))) (Nat.le_trans (Nat.succ_le_succ (Found.Pnp3388.idx_le _ tl)) hl)
    have hR : lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) (x :: tl) <= M := by
      exact Nat.le_trans (Nat.le_of_eq (acc_idx k r (x :: tl))) (Nat.le_trans (Found.Pnp3388.idx_le _ (x :: tl)) hl)
    refine ⟨Nat.le_trans (Found.Pnp2999.cvN_le _ M hR) hM, ?_, Nat.le_trans (Found.Pnp2999.cvN_le 0 M (Nat.zero_le M)) hM,
      ⟨Nat.le_trans (Found.Pnp2999.cvN_le _ M hA1) hM, Nat.le_trans (Found.Pnp2999.cvN_le _ M hA) hM⟩⟩
    refine Found.Pnp3002.vb_beq M W h8 hM _ _ _
      (Found.Pnp3011.vb_ren W k _ r _ (agree_wk3 (a := .nat) (b := .nat) (c := .list .nat) r _ x tl) hk)
      (Nat.le_trans (Found.Pnp2999.cvN_le x M (hy x (List.Mem.head tl))) hM) ?_ (hy x (List.Mem.head tl))
    show Nat.le (den (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (Env.cons (lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G) (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z))) (Env.cons acc (Env.cons a (Env.cons tl r)))) tl) (Env.cons x (Env.cons tl r)))) M
    rw [den_ren k _ r _ (agree_wk3 (a := .nat) (b := .nat) (c := .list .nat) r _ x tl)]
    exact hkM

/-- **the value bound of the index search.** -/
theorem vb_idxT0 (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (k : Tm G .nat) (ps : Tm G (.list .nat)) (r : Env G)
    (hk : VB W k r) (hps : VB W ps r) (hkM : Nat.le (den k r) M) (hy : forall y : Nat, List.Mem y (den ps r) -> Nat.le y M)
    (hl : (den ps r).length <= M) : VB W (idxT k ps) r := by
  refine ⟨?_, hps, Nat.le_trans (Found.Pnp2999.cvN_le 0 M (Nat.zero_le M)) hM, steps_idx W M h8 hM k r hk hkM _ hy hl⟩
  show (cV (vc .nat (den (idxT k ps) r))).length <= W
  rw [Found.Pnp3334.den_idxT]
  exact Nat.le_trans (Found.Pnp2999.cvN_le _ M (Nat.le_trans (Found.Pnp3388.idx_le _ _) hl)) hM

end Found.Pnp3412

#print axioms Found.Pnp3412.acc_idx
#print axioms Found.Pnp3412.steps_idx
#print axioms Found.Pnp3412.vb_idxT0
