/-
  T330 piece 3647. found/Pnp3647 -- chain 3, step c5d-15a: the value bound of the largest-exponent term meT.
  meT L bits (Pnp3046) runs the stack algebra meOps L over the tokens of the bit code and takes the head. Every value
  of this algebra is 0, a value from the stack, or a maximum with an entry of the constant table L, so when all
  entries of L are at most M every stack met by the run has all entries at most M (step_allB, run_allB; nthD_le,
  maxN_le) and at most as many entries as tokens read (len_runSt of Pnp3399). With the generic branch bounds of
  Pnp3426 and vb_chain of Pnp3425 the dispatch term has value bound W at every step (me_chain), and vb_runS of Pnp3390
  gives the value bound of the run, hence of meT (vb_meT), when 6 M + 2 and cL M Ls are at most W and the reversed
  token list has value bound W and at most Ls entries.
    * drop_allB, nthD_le, top_le, rest_allB, step_allB, run_allB, suf_len, suf_mem, vb_natsT, outB,
      me_chain, vb_meT.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3426
import found.Pnp3427
import found.Pnp3390
import found.Pnp3394
import found.Pnp3399
import found.Pnp3409
import found.Pnp3504
import found.Pnp3405
import found.Pnp3005
import found.Pnp3507

namespace Found.Pnp3647
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3005 (allB cL codeL len_revS)
open Found.Pnp3023 (stepS runSt topS restS)
open Found.Pnp3025 (TokT chainT runT envS alOf den_stepT den_c1 den_c5 den_c6)
open Found.Pnp3046 (meOps meT natsT nthNT nthD numT den_natsT den_numT mod_eq den_maxNT)
open Found.Pnp3375 (accF)
open Found.Pnp3390 (IsSuf)
open LibAccPrimeList (maxN)

theorem drop_allB (M : Nat) (a : List Nat) (ha : allB M a) : forall i : Nat,
    allB M (nrec a (fun _ acc => lcase ([] : List Nat) (fun _ tl => tl) acc) i)
  | 0 => ha
  | i + 1 => by
    show allB M (lcase ([] : List Nat) (fun _ tl => tl) (nrec a (fun _ acc => lcase ([] : List Nat) (fun _ tl => tl) acc) i))
    have h := drop_allB M a ha i
    revert h
    cases nrec a (fun _ acc => lcase ([] : List Nat) (fun _ tl => tl) acc) i with
    | nil => exact fun _ => True.intro
    | cons x l => exact fun h => h.2

theorem nthD_le (M : Nat) (a : List Nat) (ha : allB M a) (i : Nat) : nthD a i <= M := by
  show lcase 0 (fun x _ => x) (nrec a (fun _ acc => lcase ([] : List Nat) (fun _ tl => tl) acc) i) <= M
  have h := drop_allB M a ha i
  revert h
  cases nrec a (fun _ acc => lcase ([] : List Nat) (fun _ tl => tl) acc) i with
  | nil => exact fun _ => Nat.zero_le M
  | cons x l => exact fun h => h.1

theorem top_le (M d : Nat) (hd : d <= M) : forall st : List Nat, allB M st -> topS d st <= M
  | [], _ => hd
  | _ :: _, h => h.1

theorem rest_allB (M : Nat) : forall st : List Nat, allB M st -> allB M (restS st)
  | [], _ => True.intro
  | _ :: _, h => h.2

variable {G : List Ty}

/-- **one stack step keeps all entries at most M.** -/
theorem step_allB (L : List Nat) (r : Env G) (M : Nat) (hL : allB M L) (st : List Nat) (hs : allB M st) :
    forall t : Nat × Nat, allB M (stepS (alOf (meOps (G := G) L) r) st t)
  | (0, _) => ⟨Nat.zero_le M, hs⟩
  | (1, _) => ⟨top_le M 0 (Nat.zero_le M) st hs, rest_allB M st hs⟩
  | (2, _) => ⟨top_le M 0 (Nat.zero_le M) st hs, rest_allB M st hs⟩
  | (3, _) => ⟨top_le M 0 (Nat.zero_le M) st hs, rest_allB M st hs⟩
  | (4, a) => ⟨Nat.le_trans (Nat.le_of_eq (mod_eq L r a _))
      (Found.Pnp3507.maxN_le _ _ M (nthD_le M L hL a) (top_le M 0 (Nat.zero_le M) st hs)), rest_allB M st hs⟩
  | (5, _) => ⟨Nat.zero_le M, hs⟩
  | (6, _) => ⟨Nat.le_trans (Nat.le_of_eq (den_maxNT _ _ _))
      (Found.Pnp3507.maxN_le _ _ M (top_le M 0 (Nat.zero_le M) st hs) (top_le M 0 (Nat.zero_le M) _ (rest_allB M st hs))),
      rest_allB M _ (rest_allB M st hs)⟩
  | (_ + 7, _) => hs

theorem run_allB (L : List Nat) (r : Env G) (M : Nat) (hL : allB M L) :
    forall (p : List (Nat × Nat)) (st : List Nat), allB M st -> allB M (runSt (alOf (meOps (G := G) L) r) st p)
  | [], _, h => h
  | t :: p, st, h => run_allB L r M hL p _ (step_allB L r M hL st h t)

theorem suf_len {A : Type} (u : List A) : forall R : List A, IsSuf u R -> u.length <= R.length
  | [], h => by
    cases h
    exact Nat.le_refl 0
  | x :: R, h => by
    cases h with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr h' => exact Nat.le_succ_of_le (suf_len u R h')

theorem suf_mem {A : Type} (a : A) (tl : List A) : forall R : List A, IsSuf (a :: tl) R -> List.Mem a R
  | [], h => by cases h
  | x :: R, h => by
    cases h with
    | inl e => exact e ▸ List.Mem.head tl
    | inr h' => exact List.Mem.tail x (suf_mem a tl R h')

theorem vb_natsT (W M : Nat) (hM : 6 * M + 2 <= W) (e : Env G) : forall L : List Nat, allB M L ->
    (cV (vc (.list .nat) L)).length <= W -> VB W (natsT (H := G) L) e
  | [], _, hc => hc
  | x :: L, h, hc => by
    refine ⟨?_, Found.Pnp3405.vb_numT W e x (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h.1) 2) hM),
      vb_natsT W M hM e L h.2 (Nat.le_trans (Found.Pnp3405.code_suf (t := .nat) L [x]) hc)⟩
    show (cV (vc (.list .nat) (den (numT (H := G) x) e :: den (natsT (H := G) L) e))).length <= W
    rw [den_numT, den_natsT]
    exact hc

theorem outB (M W Ls : Nat) (hW : cL M Ls <= W) (x : Nat) (l : List Nat) (hx : x <= M) (hl : allB M l)
    (hlen : l.length + 1 <= Ls) : (cV (vc (.list .nat) (x :: l))).length <= W :=
  Nat.le_trans (codeL M Ls (x :: l) ⟨hx, hl⟩ hlen) hW

/-- **the dispatch term of meOps on a stack of entries at most M.** -/
theorem me_chain (L : List Nat) (r : Env G) (M W Ls : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W)
    (hL : allB M L) (hLc : (cV (vc (.list .nat) L)).length <= W) (hW : cL M Ls <= W)
    (acc : List (Ty.D .nat)) (hacc : allB M acc) (hlen : acc.length + 1 <= Ls)
    (tok : Nat × Nat) (tl : List (Nat × Nat)) (htok : (cV (vc TokT tok)).length <= W) :
    VB W (chainT (meOps (G := G) L)) (envS r acc tok tl) := by
  have cn : forall v : Nat, v <= M -> (cV (vc .nat v)).length <= W := fun v hv =>
    Nat.le_trans (Found.Pnp2999.cvN_le v M hv) hM
  have cz : (cV (vc .nat (0 : Nat))).length <= W := cn 0 (Nat.zero_le M)
  have hac : (cV (vc (.list .nat) acc)).length <= W :=
    Nat.le_trans (codeL M Ls acc hacc (Nat.le_trans (Nat.le_succ _) hlen)) hW
  have ht0 : topS (0 : Nat) acc <= M := top_le M 0 (Nat.zero_le M) acc hacc
  have hrest : allB M (restS acc) := rest_allB M acc hacc
  have lrest : (restS acc).length + 1 <= Ls := Nat.le_trans (Nat.succ_le_succ (Found.Pnp3399.len_restS acc)) hlen
  have ht1 : topS (0 : Nat) (restS acc) <= M := top_le M 0 (Nat.zero_le M) _ hrest
  have hcl : (cV (vc .nat tok.1)).length <= W := Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .nat) tok) htok
  have hcr : (cV (vc .nat tok.2)).length <= W := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .nat) tok) htok
  have hout : (cV (vc (.list .nat) (den (chainT (meOps (G := G) L)) (envS r acc tok tl)))).length <= W := by
    rw [den_stepT]
    exact Nat.le_trans (codeL M Ls _ (step_allB L r M hL acc hacc tok)
      (Nat.le_trans (Found.Pnp3399.len_step _ acc tok) hlen)) hW
  have hop1 : VB W (Tm.var (G := .nat :: G) .z) (Env.cons (topS (0 : Nat) acc) r) := cn _ ht0
  have hout1 : forall op : Tm (.nat :: G) .nat, op = .var .z ->
      (cV (vc (.list .nat) (den (Found.Pnp3025.c1 op (meOps (G := G) L)) (envS r acc tok tl)))).length <= W := by
    intro op e
    rw [den_c1, e]
    exact outB M W Ls hW _ _ ht0 hrest lrest
  have hmax4 : maxN (nthD L tok.2) (topS (0 : Nat) acc) <= M := Found.Pnp3507.maxN_le _ _ M (nthD_le M L hL tok.2) ht0
  have h4 : VB W (Found.Pnp3025.c4 (meOps (G := G) L)) (envS r acc tok tl) := by
    have hnth : Nat.le (den (nthNT (H := .nat :: .nat :: G) (natsT L) (.var (.s .z))) (Env.cons (topS (0 : Nat) acc) (Env.cons (t := .nat) tok.2 r))) M :=
      Nat.le_trans (Nat.le_of_eq ((Found.Pnp3046.den_nthNT _ _ _).trans (congrArg (fun a => nthD a tok.2) (den_natsT _ L))))
        (nthD_le M L hL tok.2)
    have hres : (cV (vc .nat (den (Found.Pnp3046.maxNT (H := .nat :: .nat :: G) (nthNT (natsT L) (.var (.s .z))) (.var .z))
        (Env.cons (topS (0 : Nat) acc) (Env.cons (t := .nat) tok.2 r))))).length <= W := by
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => (cV (vc .nat z)).length) (mod_eq L r tok.2 _))) (cn _ hmax4)
    refine Found.Pnp3426.vb_c4 W (meOps (G := G) L) r acc tok tl ?_ hac htok cz
      (Found.Pnp3504.vb_maxNT M W h8 hM _ _ _
        (Found.Pnp3409.vb_nthGT W .zero (natsT L) (.var (.s .z)) _ cz (vb_natsT W M hM _ L hL hLc) hcr)
        (cn _ ht0) hnth hres)
    rw [Found.Pnp3427.den_c4g]
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => (cV (vc (.list .nat) (z :: restS acc))).length) (mod_eq L r tok.2 _)))
      (outB M W Ls hW _ _ hmax4 hrest lrest)
  have h6 : VB W (Found.Pnp3025.c6 (meOps (G := G) L)) (envS r acc tok tl) := by
    have hres : (cV (vc .nat (den (Found.Pnp3046.maxNT (H := .nat :: .nat :: G) (.var .z) (.var (.s .z)))
        (Env.cons (topS (0 : Nat) acc) (Env.cons (t := .nat) (topS (0 : Nat) (restS acc)) r))))).length <= W := by
      rw [den_maxNT]
      exact cn _ (Found.Pnp3507.maxN_le _ _ M ht0 ht1)
    refine Found.Pnp3426.vb_c6 W (meOps (G := G) L) r acc tok tl ?_ hac cz
      (Found.Pnp3504.vb_maxNT M W h8 hM _ _ _ (cn _ ht0) (cn _ ht1) ht0 hres)
    rw [den_c6]
    show (cV (vc (.list .nat) (den (Found.Pnp3046.maxNT (H := .nat :: .nat :: G) (.var .z) (.var (.s .z)))
      (Env.cons (topS (0 : Nat) acc) (Env.cons (t := .nat) (topS (0 : Nat) (restS acc)) r)) :: restS (restS acc)))).length <= W
    rw [den_maxNT]
    exact outB M W Ls hW _ _ (Found.Pnp3507.maxN_le _ _ M ht0 ht1) (rest_allB M _ hrest)
      (Nat.le_trans (Nat.succ_le_succ (Found.Pnp3399.len_restS _)) lrest)
  exact Found.Pnp3425.vb_chain W (meOps (G := G) L) (envS r acc tok tl) hout tok.1 rfl ⟨hcl, htok⟩
    (Nat.le_trans (Nat.le_of_eq (Found.Pnp2999.cvN_len tok.1).symm) hcl)
    (Found.Pnp3426.vb_c0 W (meOps (G := G) L) r acc tok tl
      (by rw [Found.Pnp3427.den_c0g]; exact outB M W Ls hW 0 acc (Nat.zero_le M) hacc hlen) hac htok cz)
    (fun _ => Found.Pnp3426.vb_c1 W (meOps (G := G) L) r acc tok tl _ (hout1 _ rfl) hac cz hop1)
    (fun _ => Found.Pnp3426.vb_c1 W (meOps (G := G) L) r acc tok tl _ (hout1 _ rfl) hac cz hop1)
    (fun _ => Found.Pnp3426.vb_c1 W (meOps (G := G) L) r acc tok tl _ (hout1 _ rfl) hac cz hop1)
    (fun _ => h4)
    (fun _ => Found.Pnp3426.vb_c5 W (meOps (G := G) L) r acc tok tl
      (by rw [den_c5]; exact outB M W Ls hW 0 acc (Nat.zero_le M) hacc hlen) hac cz)
    (fun _ => h6)
    (fun _ => hac)

/-- **the value bound of the largest-exponent term.** -/
theorem vb_meT (L : List Nat) (bits : Tm G (.list .bool)) (r : Env G) (M W Ls : Nat)
    (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hL : allB M L) (hLc : (cV (vc (.list .nat) L)).length <= W)
    (hW : cL M Ls <= W)
    (hrt : VB W (Found.Pnp2989.revT (Found.Pnp3031.toksT bits)) r)
    (hlen : (den (Found.Pnp2989.revT (Found.Pnp3031.toksT bits)) r).length <= Ls) :
    VB W (meT L bits) r := by
  have cz : (cV (vc .nat (0 : Nat))).length <= W := Nat.le_trans (Found.Pnp2999.cvN_le 0 M (Nat.zero_le M)) hM
  have hacc : forall u : List (Nat × Nat), allB M (accF (meOps (G := G) L) r [] u) /\
      (accF (meOps (G := G) L) r [] u).length <= u.length := by
    intro u
    have e := Found.Pnp3394.accF_run (meOps (G := G) L) r [] u
    have h := Found.Pnp3399.len_runSt (alOf (meOps (G := G) L) r) (Found.Pnp2989.revS u) []
    exact (congrArg (fun l : List (Ty.D .nat) => allB M l /\ l.length <= u.length) e).mpr
      ⟨run_allB L r M hL _ [] True.intro, Nat.le_trans h (Nat.le_of_eq ((Nat.zero_add _).trans (len_revS u)))⟩
  have hrc := vb_res W _ r hrt
  refine Found.Pnp3165.vb_hd W .zero _ r cz
    (Found.Pnp3390.vb_runS W (meOps (G := G) L) (Found.Pnp3031.toksT bits) .nil r hrt
      (Nat.le_trans (codeL M Ls [] True.intro (Nat.zero_le _)) hW) (fun u hu => ?_) (fun a tl hu => ?_))
  · exact Nat.le_trans (codeL M Ls _ (hacc u).1 (Nat.le_trans (hacc u).2 (Nat.le_trans (suf_len u _ hu) hlen))) hW
  · have hl : tl.length + 1 <= Ls := Nat.le_trans (suf_len (a :: tl) _ hu) hlen
    exact me_chain L r M W Ls h8 hM hL hLc hW _ (hacc tl).1 (Nat.le_trans (Nat.succ_le_succ (hacc tl).2) hl) a tl
      (Nat.le_trans (Found.Pnp3155.code_mem TokT (suf_mem a tl _ hu)) hrc)

end Found.Pnp3647

#print axioms Found.Pnp3647.drop_allB
#print axioms Found.Pnp3647.nthD_le
#print axioms Found.Pnp3647.top_le
#print axioms Found.Pnp3647.rest_allB
#print axioms Found.Pnp3647.step_allB
#print axioms Found.Pnp3647.run_allB
#print axioms Found.Pnp3647.suf_len
#print axioms Found.Pnp3647.suf_mem
#print axioms Found.Pnp3647.vb_natsT
#print axioms Found.Pnp3647.outB
#print axioms Found.Pnp3647.me_chain
#print axioms Found.Pnp3647.vb_meT
