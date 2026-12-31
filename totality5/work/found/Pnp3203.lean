/-
  T330 piece 3203. found/Pnp3203 -- chain 3, step C3-7 s4 (TLA9f-18k, route R2): the value bound of elsT. The reduced
  class qvN is a trimmed remainder, so it has entries at most q and length at most |g| + 1 (allB_qvN, len_qvN). Every
  vector of vecs E n has entries from E and length n (mem_allBB). elsT maps qvT over vecsT; the list is bounded by
  vb_vecsT (Pnp3202), every body instance by vb_qvT (Pnp3200), and the result is the list of reduced classes, which has
  |E|^n entries (vb_elsT).
    * qv_rem, allB_qvN, len_qvN, mem_allBB, len_mapQ, allBB_mapQ, vb_elsT.
  CIC dependence: none.
-/
import found.Pnp3202
import found.Pnp3154
namespace Found.Pnp3203
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (wk1 agree_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB cLL codeLL)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3128 (vecsT den_vecsT)
open Found.Pnp3148 (qvN)
open Found.Pnp3152 (qvT w1 den_w1 elsT den_qvT)
open Found.Pnp3154 (vb_mapGT)
open Found.Pnp3169 (allB_remF len_remF)
open Found.Pnp3171 (cS)
open Found.Pnp3177 (allB_trimN len_trimN)
open Found.Pnp3200 (allBB_mono cPN vb_qvT)
open Found.Pnp3201 (cQQ)
open Found.Pnp3202 (allBB_vecs len_vecs2 cQL vb_vecsT)
open LibAccFqRounds (mapL)
open LibAccQElems (vecs)

theorem qv_rem (q g0 : Nat) (g v : List Nat) :
    qvN q (g0 :: g) v = Found.Pnp3132.trimN (Found.Pnp3120.remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1)
      (Found.Pnp3132.trimN v)) :=
  congrArg Found.Pnp3132.trimN (Found.Pnp3120.rem_divN q g0 g (Found.Pnp3132.trimN v))

theorem allB_qvN (q g0 : Nat) (g v : List Nat) : allB q (qvN q (g0 :: g) v) :=
  Eq.mpr (congrArg (allB q) (qv_rem q g0 g v)) (allB_trimN q _ (allB_remF q _ _ _))

theorem len_qvN (q g0 : Nat) (g v : List Nat) : (qvN q (g0 :: g) v).length <= g.length + 1 :=
  Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (qv_rem q g0 g v))
    (Nat.le_trans (len_trimN _) (len_remF q _ _ (Nat.succ_le_succ (Nat.zero_le _)) _))

theorem mem_allBB (M B : Nat) (x : List Nat) : forall L : List (List Nat), allBB M B L -> List.Mem x L ->
    allB M x /\ x.length <= B
  | _ :: _, h, .head _ => h.1
  | _ :: L, h, .tail _ hm => mem_allBB M B x L h.2 hm

theorem len_mapQ (f : List Nat -> List Nat) : forall L : List (List Nat), (mapL f L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mapQ f L)

theorem allBB_mapQ (M B : Nat) (f : List Nat -> List Nat) (hf : forall v, allB M (f v) /\ (f v).length <= B) :
    forall L : List (List Nat), allBB M B (mapL f L)
  | [] => True.intro
  | v :: L => ⟨hf v, allBB_mapQ M B f hf L⟩

section
variable {G : List Ty}

/-- **the value bound of elsT.** -/
theorem vb_elsT (q g0 M N B K W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (hDN : g.length + 1 + 1 <= N)
    (hL : cL M B <= W) (hLL : cLL M B K <= W) (hPN : cPN M B K <= W) (hQQ : cQQ M B K <= W) (hQL : cQL M B K <= W)
    (hDB : g.length + 1 <= B)
    (E ng : Tm G (.list .nat)) (p d n : Tm G .nat) (r : Env G)
    (vE : VB W E r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vn : VB W n r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N)
    (hEB : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEN : (den E r).length <= B)
    (hnB : Nat.le (den n r) B) (hnN : Nat.le (den n r) N) (hEK : Nat.le (Nat.pow (den E r).length (den n r)) K) :
    VB W (elsT E ng p d n) r := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hq1)
  have vV : VB W (vecsT E n) r :=
    vb_vecsT M B K W hM hL hLL hPN hQQ hQL E n r vE vn (allB_mono q M hqM _ hEB) hE1 hEN hnB hEK
  have hVB : allBB q (den n r) (vecs (den E r) (den n r)) := allBB_vecs q (den E r) hEB (den n r)
  have hf : forall x : List Nat, List.Mem x (den (vecsT E n) r) ->
      VB W (qvT (.var .z) (w1 ng) (w1 p) (w1 d)) (Env.cons (t := .list .nat) x r) := by
    intro x hx
    have hm := mem_allBB q (den n r) x _ hVB (Eq.mp (congrArg (List.Mem x) (den_vecsT E n r)) hx)
    exact vb_qvT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (Nat.succ_le_succ (Nat.zero_le _)) hDN
      (.var .z) (w1 ng) (w1 p) (w1 d) (Env.cons (t := .list .nat) x r)
      (by exact Nat.le_trans (codeL M B x (allB_mono q M hqM x hm.1) (Nat.le_trans hm.2 hnB)) hL)
      (vb_ren W ng (wk1 (.list .nat)) r _ (agree_wk1 (.list .nat) r x) vng)
      (vb_ren W p (wk1 (.list .nat)) r _ (agree_wk1 (.list .nat) r x) vp)
      (vb_ren W d (wk1 (.list .nat)) r _ (agree_wk1 (.list .nat) r x) vd)
      ((den_w1 (a := .list .nat) p r x).trans hp) ((den_w1 (a := .list .nat) d r x).trans hd) hm.1 (Nat.le_trans hm.2 hnN)
      (Eq.mpr (congrArg (allB q) (den_w1 (a := .list .nat) ng r x)) hgB)
      (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) (den_w1 (a := .list .nat) ng r x)) hgN)
  have e1 : mapL (fun x => den (qvT (G := .list .nat :: G) (.var .z) (w1 ng) (w1 p) (w1 d)) (Env.cons (t := .list .nat) x r))
      (den (vecsT E n) r) = mapL (qvN q (g0 :: g)) (vecs (den E r) (den n r)) :=
    (Found.Pnp3146.map_congr _ _ (fun v => den_qvT q g0 g _ _ _ _ (Env.cons (t := .list .nat) v r)
      ((den_w1 p r v).trans hp) ((den_w1 ng r v).trans hng) ((den_w1 d r v).trans hd)) _).trans
      (congrArg (mapL (qvN q (g0 :: g))) (den_vecsT E n r))
  have hRB : allBB M B (mapL (qvN q (g0 :: g)) (vecs (den E r) (den n r))) :=
    allBB_mapQ M B _ (fun v => ⟨allB_mono q M hqM _ (allB_qvN q g0 g v), Nat.le_trans (len_qvN q g0 g v) hDB⟩) _
  have hRK : (mapL (qvN q (g0 :: g)) (vecs (den E r) (den n r))).length <= K :=
    Nat.le_trans (Nat.le_of_eq ((len_mapQ _ _).trans (len_vecs2 _ _))) hEK
  exact vb_mapGT W (qvT (.var .z) (w1 ng) (w1 p) (w1 d)) r (vecsT E n) vV
    (Nat.le_trans (codeLL M B K [] True.intro (Nat.zero_le K)) hLL) hf
    (Eq.mpr (congrArg (fun L : List (List Nat) => (cV (vc (.list (.list .nat)) L)).length <= W) e1)
      (Nat.le_trans (codeLL M B K _ hRB hRK) hLL))

end

end Found.Pnp3203

#print axioms Found.Pnp3203.qv_rem
#print axioms Found.Pnp3203.allB_qvN
#print axioms Found.Pnp3203.len_qvN
#print axioms Found.Pnp3203.mem_allBB
#print axioms Found.Pnp3203.len_mapQ
#print axioms Found.Pnp3203.allBB_mapQ
#print axioms Found.Pnp3203.vb_elsT
