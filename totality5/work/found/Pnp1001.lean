/-
  T330 piece 1001. found/Pnp1001 -- mapping a computed map over a coded list and concatenating the
  results (route (a)-3, toward V0c in P_RM: the table tabZ m d is the concatenation of the one-bit
  values cvpZ (enc y d) over allBits m; Pnp661 collects images as a list code, here the loop appends
  the images themselves).

  catM g xs: the concatenation of g over xs. The loop of Pnp661 with the output step o ++ h (..) in
  place of o ++ enc (h (..)) []: mapR on enc c (enc (cList id xs) []) is catM of y |-> h (enc c (enc
  y [])) over xs (mapR_val), computed on the same inputs (cf_mapR); the image bound cat_le replaces
  cl_le.
    * catM, stM, hdM, gM, SM, RM, BM, mapR;
    * pM, pW, lq, mem_hd, hdM_nil, hdM_cons, gM_nil, gM_cons, iter_form, iter_all, len_cl,
      e8, cat_le, e7, sm_e, sm_e2, sm_e3, cf_gM, mapR_val, cf_mapR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp660
import found.Pnp648
import lib.Semi

namespace Found.Pnp1001

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Owf283 (cf_selS)
open Found.Pnp238 (app_assoc' len_app')
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp614 (cList)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp628 (cList_app enc_app')
open Found.Pnp645 (mem_tl)
open Found.Pnp648 (tk1_enc)

def catM (g : List Bool -> List Bool) : List (List Bool) -> List Bool
  | [] => []
  | x :: xs => g x ++ catM g xs

def stM (o r c : List Bool) : List Bool := enc o (enc r (enc c []))

section
variable (h : List Bool -> List Bool) (d0 : List Bool)

def hdM (r : List Bool) : List Bool := selE d0 (fET r) (tk 1 r).length 0

def gM (z : List Bool) : List Bool :=
  selE z (enc (fE z ++ h (enc (fE (sE (sE z))) (enc (hdM d0 (fE (sE z))) [])))
    (enc (sET (fE (sE z))) (enc (fE (sE (sE z))) []))) (tk 1 (fE (sE z))).length 0

def mapR (w : List Bool) : List Bool := fE (iterL (gM h d0) (fE (sE w)).length (stM [] (fE (sE w)) (fE w)))
end

theorem pM (o r c : List Bool) : fE (stM o r c) = o /\ fE (sE (stM o r c)) = r /\ fE (sE (sE (stM o r c))) = c := by
  refine ⟨fE_enc _ _, ?_, ?_⟩
  · show fE (sE (enc o (enc r (enc c [])))) = r
    rw [sE_enc, fE_enc]
  · show fE (sE (sE (enc o (enc r (enc c []))))) = c
    rw [sE_enc, sE_enc, fE_enc]

theorem pW (c L : List Bool) : fE (enc c (enc L [])) = c /\ fE (sE (enc c (enc L []))) = L := by
  refine ⟨fE_enc _ _, ?_⟩
  rw [sE_enc, fE_enc]

theorem lq (a b c d : Nat) : a <= a + b + c + d :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)) (Nat.le_add_right _ d)

theorem mem_hd {β : Type} (x : β) (post : List β) : forall pre : List β, x ∈ pre -> x ∈ pre ++ post
  | [], hx => by cases hx
  | y :: pre, hx => by
    cases hx with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail y (mem_hd x post pre h)

theorem hdM_nil (d0 : List Bool) : hdM d0 [] = d0 := sel_le _ _ 0 0 (Nat.le_refl 0)

theorem hdM_cons (d0 x rest : List Bool) : hdM d0 (enc x rest) = x := by
  show selE d0 (fET (enc x rest)) (tk 1 (enc x rest)).length 0 = x
  rw [tk1_enc, sel_gt _ _ 1 0 (Nat.succ_pos 0), fET_enc]

theorem gM_nil (h : List Bool -> List Bool) (d0 o c : List Bool) : gM h d0 (stM o [] c) = stM o [] c := by
  show selE (stM o [] c) _ (tk 1 (fE (sE (stM o [] c)))).length 0 = stM o [] c
  rw [(pM o [] c).2.1]
  exact sel_le _ _ 0 0 (Nat.le_refl 0)

theorem gM_cons (h : List Bool -> List Bool) (d0 o x rest c : List Bool) :
    gM h d0 (stM o (enc x rest) c) = stM (o ++ h (enc c (enc x []))) rest c := by
  have ⟨p1, p2, p3⟩ := pM o (enc x rest) c
  show selE (stM o (enc x rest) c)
    (enc (fE (stM o (enc x rest) c) ++ h (enc (fE (sE (sE (stM o (enc x rest) c))))
      (enc (hdM d0 (fE (sE (stM o (enc x rest) c)))) [])))
      (enc (sET (fE (sE (stM o (enc x rest) c)))) (enc (fE (sE (sE (stM o (enc x rest) c)))) [])))
    (tk 1 (fE (sE (stM o (enc x rest) c)))).length 0 = _
  rw [p1, p2, p3, tk1_enc, sel_gt _ _ 1 0 (Nat.succ_pos 0), hdM_cons, sET_val, sE_enc]
  rfl

theorem iter_form (h : List Bool -> List Bool) (d0 c : List Bool) : forall (i : Nat) (xs : List (List Bool)) (o : List Bool),
    Exists fun pre => Exists fun post => pre ++ post = xs /\
      iterL (gM h d0) i (stM o (cList (fun x => x) xs) c) =
        stM (o ++ catM (fun x => h (enc c (enc x []))) pre) (cList (fun x => x) post) c
  | 0, xs, o => by
    refine ⟨[], xs, rfl, ?_⟩
    show stM o _ c = stM (o ++ []) _ c
    rw [Found.Owf125.app_nil']
  | i + 1, [], o => by
    show Exists fun pre => Exists fun post => pre ++ post = [] /\
      iterL (gM h d0) i (gM h d0 (stM o [] c)) = _
    rw [gM_nil]
    exact iter_form h d0 c i [] o
  | i + 1, x :: xs, o => by
    have ⟨pre, post, e, he⟩ := iter_form h d0 c i xs (o ++ h (enc c (enc x [])))
    refine ⟨x :: pre, post, congrArg (List.cons x) e, ?_⟩
    show iterL (gM h d0) i (gM h d0 (stM o (enc x (cList (fun x => x) xs)) c)) =
      stM (o ++ (h (enc c (enc x [])) ++ catM (fun x => h (enc c (enc x []))) pre)) (cList (fun x => x) post) c
    rw [gM_cons, he, app_assoc']
    try rfl

theorem iter_all (h : List Bool -> List Bool) (d0 c : List Bool) : forall (xs : List (List Bool)) (o : List Bool) (i : Nat),
    xs.length <= i -> iterL (gM h d0) i (stM o (cList (fun x => x) xs) c) =
      stM (o ++ catM (fun x => h (enc c (enc x []))) xs) [] c
  | [], o, i, _ => by
    have fx : forall j, iterL (gM h d0) j (stM o [] c) = stM o [] c := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        show iterL (gM h d0) j (gM h d0 (stM o [] c)) = _
        rw [gM_nil]
        exact ih
    show iterL (gM h d0) i (stM o [] c) = stM (o ++ []) [] c
    rw [fx, Found.Owf125.app_nil']
  | _ :: _, _, 0, hl => absurd hl (Nat.not_succ_le_zero _)
  | x :: xs, o, i + 1, hl => by
    show iterL (gM h d0) i (gM h d0 (stM o (enc x (cList (fun x => x) xs)) c)) =
      stM (o ++ (h (enc c (enc x [])) ++ catM (fun x => h (enc c (enc x []))) xs)) [] c
    rw [gM_cons, iter_all h d0 c xs _ i (Nat.le_of_succ_le_succ hl), app_assoc']
    try rfl

theorem len_cl : forall xs : List (List Bool), xs.length <= (cList (fun x => x) xs).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    show xs.length + 1 <= (enc x (cList (fun x => x) xs)).length
    rw [enc_len]
    exact Nat.le_trans (Nat.succ_le_succ (len_cl xs))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ 1)) (Nat.add_le_add_right (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) _))

theorem e8 (L K : Nat) : K + L * K = (L + 1) * K := by lib_nat

theorem cat_le (g : List Bool -> List Bool) (H : Nat) : forall l : List (List Bool), (forall x, x ∈ l -> (g x).length <= H) ->
    (catM g l).length <= l.length * H
  | [], _ => Nat.zero_le _
  | x :: l, hl => by
    show (g x ++ catM g l).length <= (l.length + 1) * H
    rw [len_app', <- e8]
    exact Nat.add_le_add (hl x (List.Mem.head l)) (cat_le g H l (fun y hy => hl y (List.Mem.tail x hy)))

theorem e7 (A Y Z : Nat) : A + A + 2 + (Y + Y + 2 + (Z + Z + 2 + 0)) = A + A + (Y + Y + (Z + Z) + 6) := by lib_nat

/-- The loop states. -/
def SM (Dh : List Bool -> Prop) (Cc : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun o => Exists fun c => Exists fun post => z = stM o (cList (fun x => x) post) c /\ Cc c /\
    forall x, x ∈ post -> Dh (enc c (enc x []))

theorem sm_e (Dh Cc : List Bool -> Prop) (z : List Bool) (hz : SM Dh Cc z) : IsE z := by
  have ⟨o, c, post, e, _⟩ := hz
  exact ⟨o, _, e⟩

theorem sm_e2 (Dh Cc : List Bool -> Prop) (z : List Bool) (hz : SM Dh Cc z) : IsE2 z := by
  have ⟨o, c, post, e, _⟩ := hz
  exact ⟨o, _, _, e⟩

theorem sm_e3 (Dh Cc : List Bool -> Prop) (z : List Bool) (hz : SM Dh Cc z) : IsE3 z := by
  have ⟨o, c, post, e, _⟩ := hz
  exact ⟨o, _, c, [], e⟩

theorem cf_gM (h : List Bool -> List Bool) (d0 : List Bool) (Dh Cc : List Bool -> Prop) (ch : CompF Dh h)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : forall c, Cc c -> Dh (enc c (enc d0 []))) :
    CompF (SM Dh Cc) (gM h d0) := by
  have cO : CompF (SM Dh Cc) fE := cf_mono IsE _ fE cf_fst (sm_e Dh Cc)
  have cR : CompF (SM Dh Cc) (fun z => fE (sE z)) := cf_mono IsE2 _ _ cf_snd (sm_e2 Dh Cc)
  have cC : CompF (SM Dh Cc) (fun z => fE (sE (sE z))) := cf_mono IsE3 _ _ cf_third (sm_e3 Dh Cc)
  have cT1 : CompF (SM Dh Cc) (fun z => tr (tk 1 (fE (sE z))).length) :=
    cf_comp _ (fun _ => True) _ (fun y => tr y.length)
      (cf_tk2 _ (fun _ => tr 1) _ (cf_one _) cR (fun _ => 1) (fun _ _ => rfl)) (cf_len _) (fun _ _ => True.intro)
  have cD0 : CompF (SM Dh Cc) (fun _ => d0) := cf_mono (fun _ => True) _ _ cd0 (fun _ _ => True.intro)
  have cHf : CompF (SM Dh Cc) (fun z => fET (fE (sE z))) := cf_comp _ (fun _ => True) _ fET cR cf_fET (fun _ _ => True.intro)
  have cHd : CompF (SM Dh Cc) (fun z => hdM d0 (fE (sE z))) :=
    cf_selS _ (fun _ => d0) (fun z => fET (fE (sE z))) (fun z => (tk 1 (fE (sE z))).length) (fun _ => 0) cD0 cHf cT1 (cf_nil _)
  have cIn : CompF (SM Dh Cc) (fun z => enc (fE (sE (sE z))) (enc (hdM d0 (fE (sE z))) [])) :=
    cf_cons2 _ _ _ cC (cf_cons2 _ _ _ cHd (cf_nil _))
  have cH : CompF (SM Dh Cc) (fun z => h (enc (fE (sE (sE z))) (enc (hdM d0 (fE (sE z))) []))) :=
    cf_comp _ Dh _ h cIn ch (fun z hz => by
      have ⟨o, c, post, e, hc, hp⟩ := hz
      rw [e, (pM o _ c).2.1, (pM o _ c).2.2]
      cases post with
      | nil =>
        show Dh (enc c (enc (hdM d0 []) []))
        rw [hdM_nil]
        exact hd0 c hc
      | cons x xs =>
        show Dh (enc c (enc (hdM d0 (enc x (cList (fun x => x) xs))) []))
        rw [hdM_cons]
        exact hp x (List.Mem.head xs))
  have cS : CompF (SM Dh Cc) (fun z => sET (fE (sE z))) := cf_comp _ (fun _ => True) _ sET cR cf_sET (fun _ _ => True.intro)
  have cNew : CompF (SM Dh Cc) (fun z => enc (fE z ++ h (enc (fE (sE (sE z))) (enc (hdM d0 (fE (sE z))) [])))
      (enc (sET (fE (sE z))) (enc (fE (sE (sE z))) []))) :=
    cf_cons2 _ _ _ (cf_app2 _ _ _ cO cH) (cf_cons2 _ _ _ cS (cf_cons2 _ _ _ cC (cf_nil _)))
  exact cf_ext _ _ _ (cf_selS _ _ _ (fun z => (tk 1 (fE (sE z))).length) (fun _ => 0) (cf_id _) cNew cT1 (cf_nil _))
    (fun _ _ => rfl)

theorem mapR_val (h : List Bool -> List Bool) (d0 c : List Bool) (xs : List (List Bool)) :
    mapR h d0 (enc c (enc (cList (fun x => x) xs) [])) = catM (fun x => h (enc c (enc x []))) xs := by
  have ⟨p1, p2⟩ := pW c (cList (fun x => x) xs)
  show fE (iterL (gM h d0) (fE (sE (enc c (enc (cList (fun x => x) xs) [])))).length
    (stM [] (fE (sE (enc c (enc (cList (fun x => x) xs) [])))) (fE (enc c (enc (cList (fun x => x) xs) []))))) = _
  rw [p1, p2, iter_all h d0 c xs [] _ (len_cl xs)]
  exact fE_enc _ _

/-- The inputs of mapC. -/
def RM (Dh Cc : List Bool -> Prop) (h : List Bool -> List Bool) (Bh : PE) (w : List Bool) : Prop :=
  Exists fun c => Exists fun xs => w = enc c (enc (cList (fun x => x) xs) []) /\ Cc c /\
    (forall x, x ∈ xs -> Dh (enc c (enc x []))) /\ forall x, x ∈ xs -> (h (enc c (enc x []))).length <= pe Bh w.length

def BM (Bh : PE) : PE :=
  .add (.add (.mul .x (.add (.add Bh Bh) (.c 2))) (.mul .x (.add (.add Bh Bh) (.c 2)))) (.add (.add (.add .x .x) (.add .x .x)) (.c 6))

theorem cf_mapR (h : List Bool -> List Bool) (d0 : List Bool) (Dh Cc : List Bool -> Prop) (Bh : PE) (ch : CompF Dh h)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : forall c, Cc c -> Dh (enc c (enc d0 []))) :
    CompF (RM Dh Cc h Bh) (mapR h d0) := by
  have rE : forall w, RM Dh Cc h Bh w -> IsE2 w := fun w hw => by
    have ⟨c, xs, e, _⟩ := hw
    exact ⟨c, _, [], e⟩
  have cA : CompF (RM Dh Cc h Bh) (fun w => fE (sE w)) := cf_mono IsE2 _ _ cf_snd rE
  have cB : CompF (RM Dh Cc h Bh) fE := cf_mono IsE _ fE cf_fst (fun w hw => by
    have ⟨c, xs, e, _⟩ := hw
    exact ⟨c, _, e⟩)
  have cI : CompF (RM Dh Cc h Bh) (fun w => iterL (gM h d0) (fE (sE w)).length (stM [] (fE (sE w)) (fE w))) := by
    refine cf_iterG _ (SM Dh Cc) (gM h d0) (fun w => stM [] (fE (sE w)) (fE w)) (fun w => tr (fE (sE w)).length)
      (fun w => (fE (sE w)).length) (cf_gM h d0 Dh Cc ch cd0 hd0)
      (cf_cons2 _ _ _ (cf_nil _) (cf_cons2 _ _ _ cA (cf_cons2 _ _ _ cB (cf_nil _))))
      (cf_comp _ (fun _ => True) _ (fun y => tr y.length) cA (cf_len _) (fun _ _ => True.intro)) (fun _ _ => rfl)
      (BM Bh) ?_
    intro w hw i _
    have ⟨c, xs, e, hc, hd, hb⟩ := hw
    have ⟨p1, p2⟩ := pW c (cList (fun x => x) xs)
    have ew : stM [] (fE (sE w)) (fE w) = stM [] (cList (fun x => x) xs) c := by rw [e, p1, p2]
    show SM Dh Cc (iterL (gM h d0) i (stM [] (fE (sE w)) (fE w))) /\
      (iterL (gM h d0) i (stM [] (fE (sE w)) (fE w))).length <= pe (BM Bh) w.length
    rw [ew]
    have ⟨pre, post, ep, he⟩ := iter_form h d0 c i xs []
    rw [he]
    refine ⟨⟨_, c, post, rfl, hc, fun x hx => hd x (by rw [<- ep]; exact mem_tl x post pre hx)⟩, ?_⟩
    have hW : (cList (fun x => x) xs).length <= w.length := by
      rw [e, enc_len, enc_len]
      exact Nat.le_trans (Nat.le_add_left _ (c.length + c.length + 2)) (Nat.add_le_add_left (lq _ _ _ _) _)
    have hC : c.length <= w.length := by
      rw [e, enc_len]
      exact lq _ _ _ _
    have hpre : pre.length <= w.length := by
      have q : (cList (fun x => x) xs).length = (cList (fun x => x) pre).length + (cList (fun x => x) post).length := by
        rw [<- ep, cList_app, len_app']
      exact Nat.le_trans (len_cl pre) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq q.symm)) hW)
    have hpost : (cList (fun x => x) post).length <= w.length := by
      have q : (cList (fun x => x) xs).length = (cList (fun x => x) pre).length + (cList (fun x => x) post).length := by
        rw [<- ep, cList_app, len_app']
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq q.symm)) hW
    have hO : (catM (fun x => h (enc c (enc x []))) pre).length <= w.length * (pe Bh w.length + pe Bh w.length + 2) :=
      Nat.le_trans (cat_le _ (pe Bh w.length) pre (fun x hx => hb x (by rw [<- ep]; exact mem_hd x post pre hx)))
        (Nat.le_trans (Nat.mul_le_mul_right _ hpre) (Nat.mul_le_mul_left _
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))))
    show (enc ([] ++ catM (fun x => h (enc c (enc x []))) pre) (enc (cList (fun x => x) post) (enc c []))).length <= _
    rw [enc_len, enc_len, enc_len]
    exact Nat.le_trans (Nat.le_of_eq (e7 _ _ _)) (Nat.add_le_add (Nat.add_le_add hO hO)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hpost hpost) (Nat.add_le_add hC hC)) 6))
  exact cf_comp _ IsE _ fE cI cf_fst (fun w hw => by
    have ⟨c, xs, e, _⟩ := hw
    have ⟨p1, p2⟩ := pW c (cList (fun x => x) xs)
    have ⟨pre, post, _, he⟩ := iter_form h d0 c (cList (fun x => x) xs).length xs []
    show IsE (iterL (gM h d0) (fE (sE w)).length (stM [] (fE (sE w)) (fE w)))
    rw [e, p1, p2, he]
    exact ⟨_, _, rfl⟩)

end Found.Pnp1001

#print axioms Found.Pnp1001.pM
#print axioms Found.Pnp1001.pW
#print axioms Found.Pnp1001.lq
#print axioms Found.Pnp1001.mem_hd
#print axioms Found.Pnp1001.hdM_nil
#print axioms Found.Pnp1001.hdM_cons
#print axioms Found.Pnp1001.gM_nil
#print axioms Found.Pnp1001.gM_cons
#print axioms Found.Pnp1001.iter_form
#print axioms Found.Pnp1001.iter_all
#print axioms Found.Pnp1001.len_cl
#print axioms Found.Pnp1001.e8
#print axioms Found.Pnp1001.cat_le
#print axioms Found.Pnp1001.e7
#print axioms Found.Pnp1001.sm_e
#print axioms Found.Pnp1001.sm_e2
#print axioms Found.Pnp1001.sm_e3
#print axioms Found.Pnp1001.cf_gM
#print axioms Found.Pnp1001.mapR_val
#print axioms Found.Pnp1001.cf_mapR
