/-
  T330 piece 3173. found/Pnp3173 -- H67 route (i), MagU piece MU3c-28b-6r1: the pair part on points that may be empty.
  The loop's list map evaluates the query also at the empty candidate, where 2^|q| = |T| fails. padE0 pads a point by
  tr 1 when it is empty and by tr k otherwise (a unary selection, Pnp1010.cf_sel), so on points with q = [] or
  2^|q| = k it pads by tr (2^|q|) (padK_val) and the pair map still sees padded points (cat_pads0). Hence ppF0 is one
  program on tables with points that are empty or of the padded length (cf_ppF0), and it equals ppF of Pnp3131 when
  every point has the padded length (ppF0_eq).
    * padK, padE0, cf_padE0, LenT0, padK_val, cat_pads0, len0_of, ar3, rm_pad0, PP0, i20, ppF0, cf_ppF0, cat_eq, ppF0_eq.
  CIC dependence: none.
-/
import found.Pnp3131
import found.Pnp1010
import lib.Semi
namespace Found.Pnp3173
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)
open Found.Pnp3127 (PadQ pairQ padsQ cf_c cf_mapQ)
open Found.Pnp3129 (padE LenT)
open Found.Pnp3131 (mem_cl i1 i1_val i2 ppF rm_pair)
open Found.Pnp241 (selE sel_le sel_gt)

/-- the pad of a point: tr 1 when it is empty, tr k otherwise. -/
def padK (q t : List Bool) : List Bool := selE (tr 1) t q.length 0

/-- pad a point by padK. -/
def padE0 (e : List Bool) : List Bool := enc (enc (fET (sET e)) (padK (fET (sET e)) (fET e))) []

theorem cf_padE0 : CompF (fun _ => True) padE0 := by
  have cq : CompF (fun _ => True) (fun e => fET (sET e)) := cf_c sET fET cf_sET cf_fET
  have cl : CompF (fun _ => True) (fun e => tr (fET (sET e)).length) :=
    cf_c (fun e => fET (sET e)) (fun z => tr z.length) cq (Found.Owf222.cf_len _)
  have cp : CompF (fun _ => True) (fun e => padK (fET (sET e)) (fET e)) :=
    Found.Pnp1010.cf_sel _ (fun _ => tr 1) fET (fun e => (fET (sET e)).length) (fun _ => 0)
      (Found.Owf274.cf_one _) cf_fET cl (Found.Pnp271.cf_const _ (tr 0))
  exact cf_cons2 _ _ (fun _ => []) (cf_cons2 _ _ _ cq cp) (Found.Owf222.cf_nil _)

/-- every point is empty or has 2^|q| = k. -/
def LenT0 (k : Nat) : List (List Bool) -> Prop
  | [] => True
  | q :: qs => (q.length = 0 \/ pow2 q.length = k) /\ LenT0 k qs

theorem padK_val (k : Nat) (q : List Bool) (h : q.length = 0 \/ pow2 q.length = k) : padK q (tr k) = tr (pow2 q.length) := by
  unfold padK
  cases q with
  | nil => exact sel_le (tr 1) (tr k) 0 0 (Nat.le_refl 0)
  | cons b q' =>
    rw [sel_gt (tr 1) (tr k) (b :: q').length 0 (Nat.zero_lt_succ q'.length)]
    cases h with
    | inl h0 => exact nomatch h0
    | inr h1 => rw [h1]

theorem cat_pads0 (k : Nat) : forall qs : List (List Bool), LenT0 k qs ->
    catM (fun x => padE0 (enc (tr k) (enc x []))) qs = cList (fun x => x) (padsQ qs)
  | [], _ => rfl
  | q :: qs, h => by
    show padE0 (enc (tr k) (enc q [])) ++ catM (fun x => padE0 (enc (tr k) (enc x []))) qs =
      enc (enc q (tr (pow2 q.length))) (cList (fun x => x) (padsQ qs))
    rw [cat_pads0 k qs h.2]
    unfold padE0
    rw [sET_enc, fET_enc, fET_enc, padK_val k q h.1, Found.Owf318.enc_app]

theorem len0_of (k : Nat) : forall qs : List (List Bool), LenT k qs -> LenT0 k qs
  | [], _ => True.intro
  | _ :: qs, h => ⟨Or.inr h.1, len0_of k qs h.2⟩

theorem padK_len (q t : List Bool) : (padK q t).length <= t.length + 1 := by
  unfold padK
  cases q with
  | nil => exact Eq.mpr (congrArg (fun L : List Bool => L.length <= t.length + 1) (sel_le (tr 1) t 0 0 (Nat.le_refl 0))) (Nat.le_add_left 1 t.length)
  | cons b q' => rw [sel_gt (tr 1) t (b :: q').length 0 (Nat.zero_lt_succ q'.length)]; exact Nat.le_succ t.length

theorem ar3 (x c u p : Nat) (h : x <= c) (hp : p <= u + 1) :
    x + x + 2 + p + (x + x + 2 + p) + 2 + 0 <= u + u + 2 + (c + c + 2 + 0) + (u + u + 2 + (c + c + 2 + 0)) := by
  have e1 : x + x + 2 + p + (x + x + 2 + p) + 2 + 0 = ((x + x) + (x + x)) + (p + p + 6) := by lib_nat
  have e2 : u + u + 2 + (c + c + 2 + 0) + (u + u + 2 + (c + c + 2 + 0)) = ((c + c) + (c + c)) + ((u + 1) + (u + 1) + (u + u + 6)) := by
    lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h h) (Nat.add_le_add h h))
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hp hp) (Nat.le_refl 6)) (Nat.add_le_add (Nat.le_refl _) (Nat.le_add_left 6 _)))

/-- the padding map input satisfies the list-map side condition. -/
theorem rm_pad0 (k : Nat) (qs : List (List Bool)) :
    RM (fun _ => True) (fun _ => True) padE0 (.add .x .x) (enc (tr k) (enc (cList (fun y => y) qs) [])) :=
  ⟨tr k, qs, rfl, True.intro, fun _ _ => True.intro, fun x hx => by
    show (enc (enc (fET (sET (enc (tr k) (enc x [])))) (padK (fET (sET (enc (tr k) (enc x [])))) (fET (enc (tr k) (enc x []))))) []).length <=
      (enc (tr k) (enc (cList (fun y => y) qs) [])).length + (enc (tr k) (enc (cList (fun y => y) qs) [])).length
    rw [sET_enc, fET_enc, fET_enc, enc_len, enc_len, enc_len, enc_len]
    exact ar3 x.length (cList (fun y => y) qs).length (tr k).length _ (mem_cl hx) (padK_len x (tr k))⟩

/-- inputs: a table and points that are empty or have 2^|q| = |T|. -/
def PP0 (w : List Bool) : Prop :=
  Exists fun T : List Bool => Exists fun qs : List (List Bool) => w = enc T (enc (cList (fun y => y) qs) []) /\ LenT0 T.length qs

def i20 (w : List Bool) : List Bool := enc (fET w) (enc (mapR padE0 [] (i1 w)) [])
/-- the pair part on points that may be empty. -/
def ppF0 (w : List Bool) : List Bool := mapR pairQ (enc [] (tr 1)) (i20 w)

theorem mapP0_val (k : Nat) (qs : List (List Bool)) (h : LenT0 k qs) :
    mapR padE0 [] (enc (tr k) (enc (cList (fun x => x) qs) [])) = cList (fun x => x) (padsQ qs) :=
  (mapR_val padE0 [] (tr k) qs).trans (cat_pads0 k qs h)

/-- **the pair part is one program on points that may be empty.** -/
theorem cf_ppF0 : CompF PP0 ppF0 := by
  have c1 : CompF PP0 (fun z => mapR padE0 [] (i1 z)) :=
    cf_comp PP0 _ i1 (mapR padE0 []) (cf_mono _ PP0 i1 Found.Pnp3131.cf_i1 (fun _ _ => True.intro))
      (cf_mapR padE0 [] (fun _ => True) (fun _ => True) (.add .x .x) cf_padE0 (Found.Owf222.cf_nil _) (fun _ _ => True.intro))
      (fun w hw => match hw with
        | ⟨T, qs, e, _⟩ => by rw [e, i1_val]; exact rm_pad0 T.length qs)
  have c2 : CompF PP0 i20 :=
    cf_cons2 PP0 fET (fun z => enc (mapR padE0 [] (i1 z)) []) (cf_mono _ PP0 fET cf_fET (fun _ _ => True.intro))
      (cf_cons2 PP0 (fun z => mapR padE0 [] (i1 z)) (fun _ => []) c1 (Found.Owf222.cf_nil _))
  exact cf_comp PP0 _ i20 (mapR pairQ (enc [] (tr 1))) c2 (cf_mapQ (.add .x .x))
    (fun w hw => match hw with
      | ⟨T, qs, e, hL⟩ => by
        rw [e]
        unfold i20
        rw [i1_val, fET_enc, mapP0_val T.length qs hL]
        exact rm_pair T qs)

/-- **on points of the padded length it is the pair part of Pnp3131.** -/
theorem ppF0_eq (T : List Bool) (qs : List (List Bool)) (h : LenT T.length qs) :
    ppF0 (enc T (enc (cList (fun y => y) qs) [])) = ppF (enc T (enc (cList (fun y => y) qs) [])) := by
  unfold ppF0 ppF i20 i2
  rw [i1_val, fET_enc, mapP0_val T.length qs (len0_of T.length qs h), Found.Pnp3129.mapP_val T.length qs h]

end Found.Pnp3173

#print axioms Found.Pnp3173.cf_padE0
#print axioms Found.Pnp3173.padK_val
#print axioms Found.Pnp3173.cat_pads0
#print axioms Found.Pnp3173.len0_of
#print axioms Found.Pnp3173.padK_len
#print axioms Found.Pnp3173.ar3
#print axioms Found.Pnp3173.rm_pad0
#print axioms Found.Pnp3173.mapP0_val
#print axioms Found.Pnp3173.cf_ppF0
#print axioms Found.Pnp3173.ppF0_eq
