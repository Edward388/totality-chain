/-
  T330 piece 269. found/Pnp269 -- concatenating computed pieces along a list of bits (route W,
  step W2 tool: the succinct tableau is computed from short indices).

  For a piece map pc computed on the strings enc ctx (enc 1^i u), the list
  mcat pc ctx q i k = pc (ctx, i, q_0) ++ pc (ctx, i + 1, q_1) ++ ... (k pieces, u the next bit
  of q, or [] when q is used up) is computed whenever ctx, q and 1^k are. The loop state is
  enc ctx (enc 1^i (enc q' acc)); the trajectory bound is derived from the computed bounds of
  ctx, q, k and of the pieces (Pnp267.bound_of_cf), so the caller gives no bound.
    * mstep, mstep_val, mcat, dp_one_k, iter_mstep, IsMS, IsPc, cf_mstep;
    * mcat_len, cf_mcat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp267

namespace Found.Pnp269

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp238 (app_assoc')
open Found.Pnp240 (dp0)
open Found.Pnp258 (tr_add)
open Found.Pnp264 (tk_le)
open Found.Pnp265 (dp_le)
open Found.Pnp267 (bound_of_cf)

section
variable (pc : List Bool -> List Bool)

def mstep (st : List Bool) : List Bool :=
  enc (fE st) (enc (fE (sE st) ++ tr 1) (enc (dp 1 (fE (sE (sE st))))
    (sE (sE (sE st)) ++ pc (enc (fE st) (enc (fE (sE st)) (tk 1 (fE (sE (sE st)))))))))

theorem mstep_val (ctx : List Bool) (i : Nat) (q acc : List Bool) :
    mstep pc (enc ctx (enc (tr i) (enc q acc))) =
      enc ctx (enc (tr (i + 1)) (enc (dp 1 q) (acc ++ pc (enc ctx (enc (tr i) (tk 1 q)))))) := by
  unfold mstep
  rw [fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, sE_enc, tr_add]

def mcat (ctx q : List Bool) (i : Nat) : Nat -> List Bool
  | 0 => []
  | k + 1 => pc (enc ctx (enc (tr i) (tk 1 q))) ++ mcat ctx (dp 1 q) (i + 1) k

theorem dp_nil : forall k : Nat, dp k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dp_one_k (k : Nat) : forall q : List Bool, dp k (dp 1 q) = dp (k + 1) q
  | [] => by
    show dp k [] = dp (k + 1) []
    rw [dp_nil, dp_nil]
  | _ :: r => by
    show dp k (dp 0 r) = dp k r
    rw [dp0]

theorem iter_mstep : forall (k : Nat) (ctx : List Bool) (i : Nat) (q acc : List Bool),
    iterL (mstep pc) k (enc ctx (enc (tr i) (enc q acc))) =
      enc ctx (enc (tr (i + k)) (enc (dp k q) (acc ++ mcat pc ctx q i k)))
  | 0, ctx, i, q, acc => by
    show enc ctx (enc (tr i) (enc q acc)) = enc ctx (enc (tr i) (enc (dp 0 q) (acc ++ [])))
    rw [dp0, Found.Owf125.app_nil']
  | k + 1, ctx, i, q, acc => by
    show iterL (mstep pc) k (mstep pc (enc ctx (enc (tr i) (enc q acc)))) = _
    rw [mstep_val, iter_mstep k ctx (i + 1) (dp 1 q), Found.Owf255.add_succ_r i k, dp_one_k, app_assoc']
    rfl

def IsMS (st : List Bool) : Prop :=
  Exists fun ctx : List Bool => Exists fun i : Nat => Exists fun q : List Bool => Exists fun acc : List Bool =>
    st = enc ctx (enc (tr i) (enc q acc))

def IsPc (z : List Bool) : Prop :=
  Exists fun ctx : List Bool => Exists fun i : Nat => Exists fun u : List Bool => z = enc ctx (enc (tr i) u)

theorem cf_s3 : CompF IsMS (fun st => sE (sE (sE st))) := by
  have hE : forall st, IsMS st -> IsE st := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) =>
      Exists.intro ctx (Exists.intro _ e)
  have hE1 : forall st, IsMS st -> IsE (sE st) := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) => by
      rw [e, sE_enc]; exact Exists.intro (tr i) (Exists.intro _ rfl)
  have hE2 : forall st, IsMS st -> IsE (sE (sE st)) := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) => by
      rw [e, sE_enc, sE_enc]; exact Exists.intro q (Exists.intro acc rfl)
  have s1 : CompF IsMS sE := cf_mono IsE IsMS sE cf_drop hE
  have s2 : CompF IsMS (fun st => sE (sE st)) := cf_comp IsMS IsE sE sE s1 cf_drop hE1
  exact cf_comp IsMS IsE _ sE s2 cf_drop hE2

theorem cf_mstep (cpc : CompF IsPc pc) : CompF IsMS (mstep pc) := by
  have hE : forall st, IsMS st -> IsE st := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) =>
      Exists.intro ctx (Exists.intro _ e)
  have hE1 : forall st, IsMS st -> IsE (sE st) := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) => by
      rw [e, sE_enc]; exact Exists.intro (tr i) (Exists.intro _ rfl)
  have hE2 : forall st, IsMS st -> IsE (sE (sE st)) := fun st h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) => by
      rw [e, sE_enc, sE_enc]; exact Exists.intro q (Exists.intro acc rfl)
  have c0 : CompF IsMS fE := cf_mono IsE IsMS fE cf_fst hE
  have s1 : CompF IsMS sE := cf_mono IsE IsMS sE cf_drop hE
  have c1 : CompF IsMS (fun st => fE (sE st)) := cf_comp IsMS IsE sE fE s1 cf_fst hE1
  have s2 : CompF IsMS (fun st => sE (sE st)) := cf_comp IsMS IsE sE sE s1 cf_drop hE1
  have c2 : CompF IsMS (fun st => fE (sE (sE st))) := cf_comp IsMS IsE _ fE s2 cf_fst hE2
  have c3 : CompF IsMS (fun st => sE (sE (sE st))) := cf_comp IsMS IsE _ sE s2 cf_drop hE2
  have cT : CompF IsMS (fun st => tk 1 (fE (sE (sE st)))) :=
    cf_tk2 IsMS (fun _ => tr 1) _ (cf_one _) c2 (fun _ => 1) (fun _ _ => rfl)
  have cD : CompF IsMS (fun st => dp 1 (fE (sE (sE st)))) :=
    cf_dp2 IsMS (fun _ => tr 1) _ (cf_one _) c2 (fun _ => 1) (fun _ _ => rfl)
  have cIn : CompF IsMS (fun st => enc (fE st) (enc (fE (sE st)) (tk 1 (fE (sE (sE st)))))) :=
    cf_cons2 IsMS _ _ c0 (cf_cons2 IsMS _ _ c1 cT)
  have cP : CompF IsMS (fun st => pc (enc (fE st) (enc (fE (sE st)) (tk 1 (fE (sE (sE st))))))) :=
    cf_comp IsMS IsPc _ pc cIn cpc (fun st h =>
      match h with
      | Exists.intro ctx (Exists.intro i (Exists.intro q (Exists.intro acc e))) => by
        rw [e, fE_enc, sE_enc, fE_enc, sE_enc, fE_enc]
        exact Exists.intro ctx (Exists.intro i (Exists.intro _ rfl)))
  exact cf_cons2 IsMS _ _ c0 (cf_cons2 IsMS _ _ (cf_app2 IsMS _ _ c1 (cf_one _))
    (cf_cons2 IsMS _ _ cD (cf_app2 IsMS _ _ c3 cP)))

theorem mcat_len (ctx : List Bool) (M : Nat) : forall (k i : Nat) (q : List Bool),
    (forall i' u, i' < i + k -> u.length <= 1 -> (pc (enc ctx (enc (tr i') u))).length <= M) ->
    (mcat pc ctx q i k).length <= M * k
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, i, q, hp => by
    show (pc (enc ctx (enc (tr i) (tk 1 q))) ++ mcat pc ctx (dp 1 q) (i + 1) k).length <= M * k + M
    rw [Found.Owf13.len_app']
    have h1 := hp i (tk 1 q) (Nat.succ_le_succ (Nat.le_add_right i k)) (tk_le 1 q)
    have h2 := mcat_len ctx M k (i + 1) (dp 1 q) (fun i' u hi hu =>
      hp i' u (by rw [<- Found.Owf255.add_succ_r i k]; exact hi) hu)
    exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (Nat.add_comm _ _))

end

section
variable (P : List Bool -> Prop) (pc : List Bool -> List Bool) (ctxF qF : List Bool -> List Bool)
  (kF : List Bool -> Nat) (cc : CompF P ctxF) (cq : CompF P qF) (ck : CompF P (fun z => tr (kF z)))
  (cpc : CompF IsPc pc)

theorem len_of (h : List Bool -> List Bool) (c : CompF P h) : CompF P (fun z => tr (h z).length) :=
  cf_comp P (fun _ => True) h (fun y => tr y.length) c (cf_len _) (fun _ _ => True.intro)

include cc cq ck cpc in
theorem cf_mcat : CompF P (fun z => mcat pc (ctxF z) (qF z) 0 (kF z)) := by
  have ⟨Bc, hc⟩ := bound_of_cf P _ (len_of P ctxF cc)
  have ⟨Bq, hq⟩ := bound_of_cf P _ (len_of P qF cq)
  have ⟨Bk, hk⟩ := bound_of_cf P kF ck
  have ⟨Cb, hC⟩ := bound_of_cf IsPc _ (len_of IsPc pc cpc)
  let S : PE := .add (.add Bc Bq) Bk
  let S2 : PE := .add (.add S S) (.c 2)
  let Bd : PE := .add S2 (.add S2 (.add S2 (.mul (comp Cb (.add S2 (.add S2 (.c 1)))) S)))
  have c := Found.Owf229.cf_iterG P IsMS (mstep pc) (fun z => enc (ctxF z) (enc (tr 0) (enc (qF z) [])))
    (fun z => tr (kF z)) kF (cf_mstep pc cpc)
    (cf_cons2 P _ _ cc (cf_cons2 P _ _ (Found.Owf222.cf_nil P) (cf_cons2 P _ _ cq (Found.Owf222.cf_nil P))))
    ck (fun _ _ => rfl) Bd
    (fun z hz i hi => by
      rw [iter_mstep]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))) ?_
      let s := pe S z.length
      have hcs : (ctxF z).length <= s :=
        Nat.le_trans (hc z hz) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hqs : (qF z).length <= s :=
        Nat.le_trans (hq z hz) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      have hks : kF z <= s := Nat.le_trans (hk z hz) (Nat.le_add_left _ _)
      have his : 0 + i <= s := by rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_of_lt hi) hks
      have hds : (dp i (qF z)).length <= s := Nat.le_trans (dp_le i (qF z)) hqs
      let M := pe Cb (pe S2 z.length + (pe S2 z.length + 1))
      have hpiece : forall i' u, i' < 0 + i -> u.length <= 1 ->
          (pc (enc (ctxF z) (enc (tr i') u))).length <= M := fun i' u hi' hu => by
        refine Nat.le_trans (hC _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))) (pe_mono _ _ ?_ Cb)
        rw [Found.Owf140.enc_len, Found.Owf140.enc_len, tr_len]
        have hi's : i' <= s := Nat.le_trans (Nat.le_of_lt hi') his
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hcs hcs) 2)
          (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hi's hi's) 2) hu)
      have hm := mcat_len pc (ctxF z) M i 0 (qF z) hpiece
      have hM : M * i <= M * s := Nat.mul_le_mul_left M (by rw [<- Nat.zero_add i]; exact his)
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, tr_len, Found.Owf13.len_app']
      show _ <= pe S2 z.length + (pe S2 z.length + (pe S2 z.length + pe (comp Cb (.add S2 (.add S2 (.c 1)))) z.length * s))
      rw [pe_comp]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hcs hcs) 2)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add his his) 2)
          (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hds hds) 2)
            (Nat.le_trans (Nat.add_le_add_left hm 0) (by rw [Nat.zero_add]; exact hM)))))
  have c3 := cf_comp P IsMS _ (fun st => sE (sE (sE st))) c cf_s3 (fun z _ => by
    rw [iter_mstep]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  exact cf_ext P _ _ c3 (fun z _ => by
    rw [iter_mstep, sE_enc, sE_enc, sE_enc]
    rfl)

end

end Found.Pnp269

#print axioms Found.Pnp269.mstep_val
#print axioms Found.Pnp269.dp_one_k
#print axioms Found.Pnp269.iter_mstep
#print axioms Found.Pnp269.cf_s3
#print axioms Found.Pnp269.cf_mstep
#print axioms Found.Pnp269.mcat_len
#print axioms Found.Pnp269.cf_mcat
#print axioms Found.Pnp269.dp_nil
#print axioms Found.Pnp269.len_of
