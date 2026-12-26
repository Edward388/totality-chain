/-
  T330 piece 3133. found/Pnp3133 -- H67 route (i), MagU piece MU3c-28b-6a: reading the loop's coded point list back as
  a plain list of strings. The round loop stores its point list as the VL code cV (vc (list (list bool)) l). The VL
  code of a list is the encoded list of its element codes with one empty entry at the end (cV_vcL). So the list map
  of Pnp1001 decodes it: bitE turns the code of a bit into that bit and the end entry into nothing (bitP, by length
  0, 2 or more), so the map gives back a bit list (decB_val, a program on RM inputs, cf_decB, rm_decB); ptE turns the
  code of a bit list into its encoded string enc a [] and the end entry into nothing (ptE_val, ptE_nil, cf_ptE), so the
  outer map gives back the encoded string list cList id l (decLL_val), again one program (cf_decLL, rm_decLL; an entry
  costs at most twice the input plus 2).
    * lcF, cV_vcL, mem_lcF, cv_pos, len_le_cV, bitP, bitE, len_bitP, bitP_val, cf_bitE, cat_bits, cf_decB, rm_decB,
      decB_val, CL, inB, cf_inB, ptE, cf_ptE, ptE_nil, ptE_val, cat_pts, cf_decLL, rm_decLL, decLL_val.
  CIC dependence: none.
-/
import found.Pnp3131
import found.Pnp1010
namespace Found.Pnp3133
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968 (Ty vc vcL vcB)
open Found.Pnp3127 (cf_c)
open Found.Pnp3131 (mem_cl le_enc)

/-- the element codes of a VL list code, with the end entry. -/
def lcF {A : Type} (f : A -> V) : List A -> List (List Bool)
  | [] => [[]]
  | a :: l => cV (f a) :: lcF f l

theorem cV_vcL {A : Type} (f : A -> V) : forall l : List A, cV (vcL f l) = cList (fun y => y) (lcF f l)
  | [] => rfl
  | a :: l => congrArg (enc (cV (f a))) (cV_vcL f l)

theorem mem_lcF {A : Type} (f : A -> V) {x : List Bool} : forall l : List A, List.Mem x (lcF f l) ->
    Or (x = []) (Exists fun a : A => x = cV (f a))
  | [], h => by
    have h' : List.Mem x [[]] := h
    cases h' with
    | head _ => exact Or.inl rfl
    | tail _ h2 => exact nomatch (h2 : List.Mem x [])
  | a :: l, h => by
    have h' : List.Mem x (cV (f a) :: lcF f l) := h
    cases h' with
    | head _ => exact Or.inr ⟨a, rfl⟩
    | tail _ h2 => exact mem_lcF f l h2

theorem two_le (x y : Nat) : 2 <= x + x + 2 + y :=
  Nat.le_trans (Nat.le_add_left 2 (x + x)) (Nat.le_add_right _ y)

theorem cv_pos : forall v : V, 0 < (cV v).length
  | .nil => Nat.zero_lt_succ 1
  | .cons a b => by
    show 0 < (enc (cV a) (cV b)).length
    rw [enc_len]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (two_le _ _)

theorem len_le_cV {A : Type} (f : A -> V) : forall l : List A, l.length <= (cV (vcL f l)).length
  | [] => Nat.zero_le _
  | a :: l => by
    show l.length + 1 <= (enc (cV (f a)) (cV (vcL f l))).length
    rw [enc_len]
    exact Nat.le_trans (Nat.succ_le_succ (len_le_cV f l))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ 1)) (Nat.add_le_add (Nat.le_trans (Nat.le_succ 1) (two_le _ 0)) (Nat.le_refl _)))

/-- the bit of a bit code; the end entry gives nothing. -/
def bitP (u : List Bool) : List Bool := selE [] (selE [false] [true] u.length 2) u.length 0
def bitE (e : List Bool) : List Bool := bitP (fET (sET e))

theorem len_bitP (u : List Bool) : (bitP u).length <= 1 := by
  unfold bitP
  cases Nat.decLe u.length 0 with
  | isTrue h => rw [sel_le _ _ _ _ h]; exact Nat.zero_le 1
  | isFalse h =>
    rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h)]
    cases Nat.decLe u.length 2 with
    | isTrue h2 => rw [sel_le _ _ _ _ h2]; exact Nat.le_refl 1
    | isFalse h2 => rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h2)]; exact Nat.le_refl 1

theorem bitP_val (b : Bool) : bitP (cV (vc .bool b)) = [b] := by
  cases b with
  | false => rfl
  | true => rfl

theorem cf_len1 : CompF (fun _ => True) (fun z => tr (fET (sET z)).length) :=
  cf_c (fun z => fET (sET z)) (fun z => tr z.length) (cf_c sET fET cf_sET cf_fET) (Found.Owf222.cf_len _)

theorem cf_bitE : CompF (fun _ => True) bitE :=
  Found.Pnp1010.cf_sel _ (fun _ => []) (fun z => selE [false] [true] (fET (sET z)).length 2) (fun z => (fET (sET z)).length)
    (fun _ => 0) (Found.Pnp271.cf_const _ _)
    (Found.Pnp1010.cf_sel _ (fun _ => [false]) (fun _ => [true]) (fun z => (fET (sET z)).length) (fun _ => 2)
      (Found.Pnp271.cf_const _ _) (Found.Pnp271.cf_const _ _) cf_len1 (Found.Pnp271.cf_const _ (tr 2)))
    cf_len1 (Found.Pnp271.cf_const _ (tr 0))

theorem cat_bits (c : List Bool) : forall a : List Bool,
    catM (fun x => bitE (enc c (enc x []))) (lcF (vc .bool) a) = a
  | [] => by
    show bitE (enc c (enc [] [])) ++ [] = []
    unfold bitE
    rw [sET_enc, fET_enc]
    rfl
  | b :: a => by
    show bitE (enc c (enc (cV (vc .bool b)) [])) ++ catM (fun x => bitE (enc c (enc x []))) (lcF (vc .bool) a) = b :: a
    rw [cat_bits c a]
    unfold bitE
    rw [sET_enc, fET_enc, bitP_val]
    rfl

theorem cf_decB (Cc : List Bool -> Prop) : CompF (RM (fun _ => True) Cc bitE (.c 1)) (mapR bitE []) :=
  cf_mapR bitE [] (fun _ => True) Cc (.c 1) cf_bitE (Found.Owf222.cf_nil _) (fun _ _ => True.intro)

theorem rm_decB (Cc : List Bool -> Prop) (c : List Bool) (xs : List (List Bool)) (hc : Cc c) :
    RM (fun _ => True) Cc bitE (.c 1) (enc c (enc (cList (fun y => y) xs) [])) :=
  ⟨c, xs, rfl, hc, fun _ _ => True.intro, fun x _ => by
    show (bitP (fET (sET (enc c (enc x []))))).length <= 1
    exact len_bitP _⟩

/-- **a VL bit-list code decodes to its bit list.** -/
theorem decB_val (c a : List Bool) : mapR bitE [] (enc c (enc (cV (vc (.list .bool) a)) [])) = a := by
  rw [show cV (vc (.list .bool) a) = cList (fun y => y) (lcF (vc .bool) a) from cV_vcL (vc .bool) a]
  exact (mapR_val bitE [] c (lcF (vc .bool) a)).trans (cat_bits c a)

/-- map elements whose entry is an encoded list. -/
def CL (e : List Bool) : Prop :=
  Exists fun c : List Bool => Exists fun xs : List (List Bool) => e = enc c (enc (cList (fun y => y) xs) [])

def inB (z : List Bool) : List Bool := enc [] (enc (fET (sET z)) [])

theorem cf_inB : CompF (fun _ => True) inB :=
  cf_cons2 _ (fun _ => []) (fun z => enc (fET (sET z)) []) (Found.Owf222.cf_nil _)
    (cf_cons2 _ (fun z => fET (sET z)) (fun _ => []) (cf_c sET fET cf_sET cf_fET) (Found.Owf222.cf_nil _))

/-- the encoded string of a bit-list code; the end entry gives nothing. -/
def ptE (e : List Bool) : List Bool := selE [] (enc (mapR bitE [] (inB e)) []) (fET (sET e)).length 0

theorem cf_ptE : CompF CL ptE := by
  have c1 : CompF CL (fun z => mapR bitE [] (inB z)) :=
    cf_comp CL _ inB (mapR bitE []) (cf_mono _ CL inB cf_inB (fun _ _ => True.intro)) (cf_decB (fun _ => True))
      (fun z hz => match hz with
        | ⟨c, xs, e⟩ => by
          rw [e]
          unfold inB
          rw [sET_enc, fET_enc]
          exact rm_decB (fun _ => True) [] xs True.intro)
  have c2 : CompF CL (fun z => enc (mapR bitE [] (inB z)) []) :=
    cf_cons2 CL _ (fun _ => []) c1 (Found.Owf222.cf_nil _)
  exact Found.Pnp1010.cf_sel CL (fun _ => []) (fun z => enc (mapR bitE [] (inB z)) []) (fun z => (fET (sET z)).length)
    (fun _ => 0) (Found.Pnp271.cf_const _ _) c2 (cf_mono _ CL _ cf_len1 (fun _ _ => True.intro))
    (Found.Pnp271.cf_const _ (tr 0))

theorem ptE_nil (c : List Bool) : ptE (enc c (enc [] [])) = [] := by
  unfold ptE
  rw [sET_enc, fET_enc]
  exact sel_le _ _ _ _ (Nat.le_refl 0)

theorem ptE_val (c a : List Bool) : ptE (enc c (enc (cV (vc (.list .bool) a)) [])) = enc a [] := by
  unfold ptE
  rw [sET_enc, fET_enc, sel_gt _ _ _ _ (cv_pos _)]
  unfold inB
  rw [sET_enc, fET_enc, decB_val]

theorem cat_pts (c : List Bool) : forall l : List (List Bool),
    catM (fun x => ptE (enc c (enc x []))) (lcF (vc (.list .bool)) l) = cList (fun y => y) l
  | [] => by
    show ptE (enc c (enc [] [])) ++ [] = []
    rw [ptE_nil]
    rfl
  | a :: l => by
    show ptE (enc c (enc (cV (vc (.list .bool) a)) [])) ++ catM (fun x => ptE (enc c (enc x []))) (lcF (vc (.list .bool)) l) =
      enc a (cList (fun y => y) l)
    rw [ptE_val, cat_pts c l]
    exact Found.Owf318.enc_app a _

theorem cf_decLL (Cc : List Bool -> Prop) (Bh : PE) : CompF (RM CL Cc ptE Bh) (mapR ptE []) :=
  cf_mapR ptE [] CL Cc Bh cf_ptE (Found.Owf222.cf_nil _) (fun c _ => ⟨c, [], rfl⟩)

theorem ar3 (a W : Nat) (h : a <= W) : a + a + 2 + 0 <= W + W + 2 := by
  show a + a + 2 <= W + W + 2
  exact Nat.add_le_add (Nat.add_le_add h h) (Nat.le_refl 2)

theorem cl_le (c L : List Bool) : L.length <= (enc c (enc L [])).length := by
  rw [enc_len]
  exact Nat.le_trans (le_enc L []) (Nat.le_add_left _ _)

/-- the outer map input satisfies the list-map side condition. -/
theorem rm_decLL (Cc : List Bool -> Prop) (c : List Bool) (l : List (List Bool)) (hc : Cc c) :
    RM CL Cc ptE (.add (.add .x .x) (.c 2)) (enc c (enc (cV (vc (.list (.list .bool)) l)) [])) := by
  have e : cV (vc (.list (.list .bool)) l) = cList (fun y => y) (lcF (vc (.list .bool)) l) := cV_vcL (vc (.list .bool)) l
  refine ⟨c, lcF (vc (.list .bool)) l, by rw [e], hc, fun x hx => ?_, fun x hx => ?_⟩
  · cases mem_lcF (vc (.list .bool)) l hx with
    | inl h0 => exact ⟨c, [], by rw [h0]; rfl⟩
    | inr ha => match ha with
      | ⟨a, ea⟩ => exact ⟨c, lcF (vc .bool) a, by rw [ea, show cV (vc (.list .bool) a) = cList (fun y => y) (lcF (vc .bool) a) from cV_vcL (vc .bool) a]⟩
  · show (ptE (enc c (enc x []))).length <=
      (enc c (enc (cV (vc (.list (.list .bool)) l)) [])).length + (enc c (enc (cV (vc (.list (.list .bool)) l)) [])).length + 2
    have hxL : x.length <= (enc c (enc (cV (vc (.list (.list .bool)) l)) [])).length := by
      have h1 := mem_cl hx
      rw [<- e] at h1
      exact Nat.le_trans h1 (cl_le c _)
    cases mem_lcF (vc (.list .bool)) l hx with
    | inl h0 => rw [h0, ptE_nil]; exact Nat.zero_le _
    | inr ha => match ha with
      | ⟨a, ea⟩ =>
        have hp : ptE (enc c (enc x [])) = enc a [] := by rw [ea]; exact ptE_val c a
        rw [hp, enc_len (a : List Bool) []]
        rw [ea] at hxL
        exact ar3 (List.length (α := Bool) a) _ (Nat.le_trans (len_le_cV (vc .bool) a) hxL)

/-- **the coded point list decodes to the encoded string list.** -/
theorem decLL_val (c : List Bool) (l : List (List Bool)) :
    mapR ptE [] (enc c (enc (cV (vc (.list (.list .bool)) l)) [])) = cList (fun y => y) l := by
  rw [show cV (vc (.list (.list .bool)) l) = cList (fun y => y) (lcF (vc (.list .bool)) l) from cV_vcL (vc (.list .bool)) l]
  exact (mapR_val ptE [] c (lcF (vc (.list .bool)) l)).trans (cat_pts c l)

end Found.Pnp3133

#print axioms Found.Pnp3133.cV_vcL
#print axioms Found.Pnp3133.mem_lcF
#print axioms Found.Pnp3133.two_le
#print axioms Found.Pnp3133.cv_pos
#print axioms Found.Pnp3133.len_le_cV
#print axioms Found.Pnp3133.len_bitP
#print axioms Found.Pnp3133.bitP_val
#print axioms Found.Pnp3133.cf_len1
#print axioms Found.Pnp3133.cf_bitE
#print axioms Found.Pnp3133.cat_bits
#print axioms Found.Pnp3133.cf_decB
#print axioms Found.Pnp3133.rm_decB
#print axioms Found.Pnp3133.decB_val
#print axioms Found.Pnp3133.cf_inB
#print axioms Found.Pnp3133.cf_ptE
#print axioms Found.Pnp3133.ptE_nil
#print axioms Found.Pnp3133.ptE_val
#print axioms Found.Pnp3133.cat_pts
#print axioms Found.Pnp3133.cf_decLL
#print axioms Found.Pnp3133.ar3
#print axioms Found.Pnp3133.cl_le
#print axioms Found.Pnp3133.rm_decLL
#print axioms Found.Pnp3133.decLL_val
