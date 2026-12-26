/-
  T330 piece 3131. found/Pnp3131 -- H67 route (i), MagU piece MU3c-28b-5c: the pair part from (table, point list) by one
  program. ppF w first pads the points of w = enc T (enc (cList id qs) []) by the unary table length (Pnp3129 padE map)
  and then reads every point's table bit (Pnp3127 pairQ map). Both list maps need their output-length side condition
  (Pnp1001.RM): a padded point costs at most twice the map input (rm_pad, with mem_cl: an entry of an encoded list is not
  longer than the list) and a pair entry at most twice the map input (rm_pair, tk_le). So ppF is one program on the
  inputs PP (table, points with 2^|q| = |T|) (cf_ppF), and when every point indexes inside T its value is the pair
  chain pchain (pairsOf (nthD T o val) qs) (ppF_val).
    * mem_cl, tk_le, ar1, ar2, rm_pad, mem_pads, PP, i1, i2, ppF, cf_i1, cf_ppF, ppF_val.
  CIC dependence: none.
-/
import found.Pnp3129
import found.Owf140
import lib.Semi
namespace Found.Pnp3131
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf37 (tk dp)
open Found.Owf295 (val)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR RM)
open Found.Pnp3127 (PadQ pairQ padsQ InT nthD cf_mapQ mapQ_val cf_c xE qE xE_val)
open Found.Pnp3129 (padE LenT cf_mapP mapP_val)

theorem le_enc (x y : List Bool) : x.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_trans (Nat.le_add_right x.length x.length) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

theorem mem_cl {x : List Bool} : forall {xs : List (List Bool)}, List.Mem x xs -> x.length <= (cList (fun y => y) xs).length
  | _, List.Mem.head as => le_enc x (cList (fun y => y) as)
  | a :: as, List.Mem.tail _ h => by
    show x.length <= (enc a (cList (fun y => y) as)).length
    rw [enc_len]
    exact Nat.le_trans (mem_cl h) (Nat.le_add_left _ _)

theorem tk_le : forall (n : Nat) (w : List Bool), (tk n w).length <= n
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: l => Nat.succ_le_succ (tk_le n l)

theorem ar1 (x c u : Nat) (h : x <= c) :
    x + x + 2 + u + (x + x + 2 + u) + 2 + 0 <= u + u + 2 + (c + c + 2 + 0) + (u + u + 2 + (c + c + 2 + 0)) := by
  have e1 : x + x + 2 + u + (x + x + 2 + u) + 2 + 0 = ((x + x) + (x + x)) + ((u + u) + 6) := by lib_nat
  have e2 : u + u + 2 + (c + c + 2 + 0) + (u + u + 2 + (c + c + 2 + 0)) = ((c + c) + (c + c)) + ((u + u) + ((u + u) + 8)) := by
    lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h h) (Nat.add_le_add h h))
    (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right 6 2) (Nat.le_add_left 8 _)))

theorem ar2 (q P T t : Nat) (hq : q <= P) (ht : t <= 1) :
    q + q + 2 + t + (q + q + 2 + t) + 2 + 0 <= T + T + 2 + (P + P + 2 + 0) + (T + T + 2 + (P + P + 2 + 0)) := by
  have e1 : q + q + 2 + t + (q + q + 2 + t) + 2 + 0 = ((q + q) + (q + q)) + (t + t + 6) := by lib_nat
  have e2 : T + T + 2 + (P + P + 2 + 0) + (T + T + 2 + (P + P + 2 + 0)) = ((P + P) + (P + P)) + ((T + T + (T + T)) + 8) := by
    lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq hq) (Nat.add_le_add hq hq))
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add ht ht) (Nat.le_refl 6)) (Nat.le_add_left 8 _))

/-- the padding map input satisfies the list-map side condition. -/
theorem rm_pad (k : Nat) (qs : List (List Bool)) :
    RM (fun _ => True) (fun _ => True) padE (.add .x .x) (enc (tr k) (enc (cList (fun y => y) qs) [])) :=
  ⟨tr k, qs, rfl, True.intro, fun _ _ => True.intro, fun x hx => by
    show (enc (enc (fET (sET (enc (tr k) (enc x [])))) (fET (enc (tr k) (enc x [])))) []).length <=
      (enc (tr k) (enc (cList (fun y => y) qs) [])).length + (enc (tr k) (enc (cList (fun y => y) qs) [])).length
    rw [sET_enc, fET_enc, fET_enc, enc_len, enc_len, enc_len, enc_len]
    exact ar1 x.length (cList (fun y => y) qs).length (tr k).length (mem_cl hx)⟩

theorem mem_pads {x : List Bool} : forall qs : List (List Bool), List.Mem x (padsQ qs) ->
    Exists fun q : List Bool => x = enc q (tr (pow2 q.length))
  | [], h => nomatch (h : List.Mem x [])
  | q :: qs, h => by
    have h' : List.Mem x (enc q (tr (pow2 q.length)) :: padsQ qs) := h
    cases h' with
    | head _ => exact ⟨q, rfl⟩
    | tail _ h2 => exact mem_pads qs h2

/-- inputs: a table and points with 2^|q| = |T|. -/
def PP (w : List Bool) : Prop :=
  Exists fun T : List Bool => Exists fun qs : List (List Bool) => w = enc T (enc (cList (fun y => y) qs) []) /\ LenT T.length qs

def i1 (w : List Bool) : List Bool := enc (tr (fET w).length) (sET w)
def i2 (w : List Bool) : List Bool := enc (fET w) (enc (mapR padE [] (i1 w)) [])
/-- the pair part. -/
def ppF (w : List Bool) : List Bool := mapR pairQ (enc [] (tr 1)) (i2 w)

theorem cf_i1 : CompF (fun _ => True) i1 :=
  cf_cons2 _ (fun z => tr (fET z).length) sET (cf_c fET (fun z => tr z.length) cf_fET (Found.Owf222.cf_len _)) cf_sET

theorem i1_val (T : List Bool) (qs : List (List Bool)) :
    i1 (enc T (enc (cList (fun y => y) qs) [])) = enc (tr T.length) (enc (cList (fun y => y) qs) []) := by
  unfold i1
  rw [fET_enc, sET_enc]

/-- the pair map input satisfies the list-map side condition. -/
theorem rm_pair (T : List Bool) (qs : List (List Bool)) :
    RM PadQ (fun _ => True) pairQ (.add .x .x) (enc T (enc (cList (fun y => y) (padsQ qs)) [])) :=
  ⟨T, padsQ qs, rfl, True.intro, fun x hx => match mem_pads _ hx with
    | ⟨q, e⟩ => ⟨T, q, by rw [e]⟩, fun x hx => by
    have hx' := mem_cl hx
    match mem_pads _ hx with
    | ⟨q, e⟩ =>
      have hq : q.length <= (cList (fun y => y) (padsQ qs)).length := by
        rw [e] at hx'
        exact Nat.le_trans (le_enc q _) hx'
      show (pairQ (enc T (enc x []))).length <=
        (enc T (enc (cList (fun y => y) (padsQ qs)) [])).length + (enc T (enc (cList (fun y => y) (padsQ qs)) [])).length
      unfold pairQ qE
      rw [e, xE_val, fET_enc, enc_len, enc_len, enc_len, enc_len]
      exact ar2 q.length _ T.length _ hq (tk_le 1 _)⟩

/-- **the pair part is one program.** -/
theorem cf_ppF : CompF PP ppF := by
  have c1 : CompF PP (fun z => mapR padE [] (i1 z)) :=
    cf_comp PP _ i1 (mapR padE []) (cf_mono _ PP i1 cf_i1 (fun _ _ => True.intro)) (cf_mapP (.add .x .x))
      (fun w hw => match hw with
        | ⟨T, qs, e, _⟩ => by rw [e, i1_val]; exact rm_pad T.length qs)
  have c2 : CompF PP i2 :=
    cf_cons2 PP fET (fun z => enc (mapR padE [] (i1 z)) []) (cf_mono _ PP fET cf_fET (fun _ _ => True.intro))
      (cf_cons2 PP (fun z => mapR padE [] (i1 z)) (fun _ => []) c1 (Found.Owf222.cf_nil _))
  exact cf_comp PP _ i2 (mapR pairQ (enc [] (tr 1))) c2 (cf_mapQ (.add .x .x))
    (fun w hw => match hw with
      | ⟨T, qs, e, hL⟩ => by
        rw [e]
        unfold i2
        rw [i1_val, fET_enc, mapP_val T.length qs hL]
        exact rm_pair T qs)

/-- **its value is the pair chain of the table bits.** -/
theorem ppF_val (T : List Bool) (qs : List (List Bool)) (hL : LenT T.length qs) (hI : InT T qs) :
    ppF (enc T (enc (cList (fun y => y) qs) [])) = Found.Pnp2629.pchain (Found.Pnp2673.pairsOf (fun q => nthD T (val q)) qs) := by
  unfold ppF i2
  rw [i1_val, fET_enc, mapP_val T.length qs hL]
  exact mapQ_val T qs hI

end Found.Pnp3131

#print axioms Found.Pnp3131.le_enc
#print axioms Found.Pnp3131.mem_cl
#print axioms Found.Pnp3131.tk_le
#print axioms Found.Pnp3131.ar1
#print axioms Found.Pnp3131.ar2
#print axioms Found.Pnp3131.rm_pad
#print axioms Found.Pnp3131.mem_pads
#print axioms Found.Pnp3131.cf_i1
#print axioms Found.Pnp3131.i1_val
#print axioms Found.Pnp3131.rm_pair
#print axioms Found.Pnp3131.cf_ppF
#print axioms Found.Pnp3131.ppF_val
