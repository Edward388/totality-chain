/-
  T330 piece 3177. found/Pnp3177 -- chain 3, step C3-7 s4 (TLA9f-16y, route R2): the value bound of trimming.
  czN keeps entries at most M and grows the length by at most one (allB_czN, len_czN), so trimN keeps entries at most M
  and does not grow the length (allB_trimN, len_trimN). One step stepTr of trimT on a state acc = trimN tl satisfies
  the value bound when x <= M and |acc| + 1 <= N (vb_stepTr), and so trimT l satisfies the value bound when the entries
  of l are at most M, |l| <= N and W covers 6M + 2, 8 and cL M N (vb_trimT).
    * allB_czN, len_czN, allB_trimN, len_trimN, acc_trim, vb_stepTr, vb_trimT.
  CIC dependence: none.
-/
import found.Pnp3172
import found.Pnp3136
namespace Found.Pnp3177
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (isZT)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_isZ)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3055 (lrec_congr)
open Found.Pnp3132 (czN trimN)
open Found.Pnp3136 (LN stepTr trimT stepTr_val trim_run den_trimT)

theorem allB_czN (M x : Nat) (hx : Nat.le x M) : forall acc : List Nat, allB M acc -> allB M (czN x acc)
  | [], _ => by
    cases x with
    | zero => exact True.intro
    | succ k => exact ⟨hx, True.intro⟩
  | _ :: _, h => ⟨hx, h⟩

theorem len_czN (x : Nat) : forall acc : List Nat, (czN x acc).length <= acc.length + 1
  | [] => by
    cases x with
    | zero => exact Nat.zero_le 1
    | succ k => exact Nat.le_refl 1
  | _ :: _ => Nat.le_refl _

theorem allB_trimN (M : Nat) : forall l : List Nat, allB M l -> allB M (trimN l)
  | [], _ => True.intro
  | x :: l, h => allB_czN M x h.1 (trimN l) (allB_trimN M l h.2)

theorem len_trimN : forall l : List Nat, (trimN l).length <= l.length
  | [] => Nat.le_refl 0
  | x :: l => Nat.le_trans (len_czN x (trimN l)) (Nat.succ_le_succ (len_trimN l))

section
variable {G : List Ty}

theorem acc_trim (r : Env G) (tl : List Nat) :
    lrec ([] : List Nat) (fun a tl acc => den (G := LN :: .nat :: LN :: G) stepTr (Env.cons acc (Env.cons a (Env.cons tl r)))) tl =
      trimN tl :=
  (lrec_congr (A := List Nat) (B := Nat) ([] : List Nat)
    (fun x tl acc => den (G := LN :: .nat :: LN :: G) stepTr (Env.cons acc (Env.cons x (Env.cons tl r))))
    (fun x _ acc => czN x acc) (stepTr_val r) tl).trans (trim_run tl)

/-- **one trimming step satisfies the value bound.** -/
theorem vb_stepTr (M N W : Nat) (hM : 6 * M + 2 <= W) (h8 : 8 <= W) (hL : cL M N <= W)
    (r : Env G) (x : Nat) (tl acc : List Nat) (hx : Nat.le x M) (hA : allB M acc) (hN : acc.length + 1 <= N) :
    VB W stepTr (Env.cons (t := LN) acc (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) := by
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hN0 : acc.length <= N := Nat.le_trans (Nat.le_succ _) hN
  have vx : VB W (G := LN :: .nat :: LN :: G) (.var (.s .z)) (Env.cons (t := LN) acc (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) :=
    nb M W hM x hx
  have vnil : VB W (G := LN :: .nat :: LN :: G) (Tm.nil (t := .nat)) (Env.cons (t := LN) acc (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) :=
    hcl [] True.intro (Nat.zero_le N)
  have hz : (cV (vc (.list .nat) (czN x []))).length <= W :=
    hcl _ (allB_czN M x hx [] True.intro) (Nat.le_trans (len_czN x []) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN))
  have hite : (cV (vc (.list .nat) (den (G := LN :: .nat :: LN :: G) (.ite (isZT (.var (.s .z))) .nil (.cons (.var (.s .z)) .nil))
      (Env.cons (t := LN) acc (Env.cons (t := .nat) x (Env.cons (t := LN) tl r)))))).length <= W := by
    cases x with
    | zero => exact hz
    | succ k => exact hz
  refine ⟨?_, hcl acc hA hN0, ⟨hite, vb_isZ W h8 _ _ vx, vnil, ⟨?_, vx, vnil⟩⟩, fun y tl' e => ?_⟩
  · refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) (stepTr_val r x tl acc)) ?_
    exact hcl _ (allB_czN M x hx acc hA) (Nat.le_trans (len_czN x acc) hN)
  · exact hcl [x] ⟨hx, True.intro⟩ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN)
  · refine ⟨?_, nb M W hM x hx, ?_⟩
    · show (cV (vc (.list .nat) (x :: (acc : List Nat)))).length <= W
      exact hcl (x :: acc) ⟨hx, hA⟩ hN
    · show (cV (vc (.list .nat) (acc : List Nat))).length <= W
      exact hcl acc hA hN0

/-- **the value bound of trimming.** -/
theorem vb_trimT (M N W : Nat) (hM : 6 * M + 2 <= W) (h8 : 8 <= W) (hL : cL M N <= W)
    (l : Tm G LN) (r : Env G) (hl : VB W l r) (hB : allB M (den l r)) (hN : (den l r).length <= N) : VB W (trimT l) r := by
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  refine ⟨?_, hl, hcl [] True.intro (Nat.zero_le N), ?_⟩
  · refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) (den_trimT l r)) ?_
    exact hcl _ (allB_trimN M _ hB) (Nat.le_trans (len_trimN _) hN)
  · refine rec_inv _ (fun u => allB M u /\ u.length <= N) (fun x tl hq => ?_)
      (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) (den l r) ⟨hB, hN⟩
    refine Eq.mpr (congrArg (fun a : List Nat => VB W stepTr (Env.cons (t := LN) a (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))))
      (acc_trim r tl)) ?_
    exact vb_stepTr M N W hM h8 hL r x tl (trimN tl) hq.1.1 (allB_trimN M tl hq.1.2)
      (Nat.le_trans (Nat.succ_le_succ (len_trimN tl)) hq.2)

end

end Found.Pnp3177

#print axioms Found.Pnp3177.allB_czN
#print axioms Found.Pnp3177.len_czN
#print axioms Found.Pnp3177.allB_trimN
#print axioms Found.Pnp3177.len_trimN
#print axioms Found.Pnp3177.acc_trim
#print axioms Found.Pnp3177.vb_stepTr
#print axioms Found.Pnp3177.vb_trimT
