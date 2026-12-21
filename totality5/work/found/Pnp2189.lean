/-
  T330 piece 2189. found/Pnp2189 -- the block walk is a computed iteration (4th cell, hNo step H6: walk B v
  0 N i of the advice-bit checker picks block i / B and place i mod B when i < B N, else false).

  walk is a copy of totality4 lib/acc/AccChkLBb.walk. One step stW moves from (s, i) to (s+1, i-B) when
  B <= i and stays otherwise; after c steps (itW) the walk is wv B v (s+c) at the reached pair (walk_itW):
  v s' i' when i' < B and s' < s + c, else false. On strings the step is gW on enc (tr s) (enc (tr i) (tr B)),
  a selection between the two cases (gW_val); its iteration is itW (iterW) and is computed (cf_itW).
    * walk, wv, stW, itW, zero_sub', sub_succ', dp_trS, walk_itW, gW, gW_val, iterW, itW_le, cf_gW, cf_itW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2188

namespace Found.Pnp2189

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp241 (selE sel_le sel_gt)

def walk (B : Nat) (v : Nat -> Nat -> Bool) : Nat -> Nat -> Nat -> Bool
  | _, 0, _ => false
  | s, c + 1, i => match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)

def wv (B : Nat) (v : Nat -> Nat -> Bool) (lim : Nat) (p : Nat × Nat) : Bool :=
  match Nat.decLt p.2 B with
  | isTrue _ => (match Nat.decLt p.1 lim with
    | isTrue _ => v p.1 p.2
    | isFalse _ => false)
  | isFalse _ => false

def stW (B : Nat) (p : Nat × Nat) : Nat × Nat :=
  match Nat.decLe B p.2 with
  | isTrue _ => (p.1 + 1, p.2 - B)
  | isFalse _ => p

def itW (B : Nat) : Nat -> Nat × Nat -> Nat × Nat
  | 0, p => p
  | c + 1, p => itW B c (stW B p)

theorem zero_sub' : forall B : Nat, 0 - B = 0
  | 0 => rfl
  | B + 1 => congrArg Nat.pred (zero_sub' B)

theorem sub_succ' (i : Nat) : forall B : Nat, (i + 1) - (B + 1) = i - B
  | 0 => rfl
  | B + 1 => congrArg Nat.pred (sub_succ' i B)

theorem dp_trS : forall (B i : Nat), dp B (tr i) = tr (i - B)
  | 0, i => Found.Pnp240.dp0 (tr i)
  | B + 1, 0 => by
    show [] = tr (0 - (B + 1))
    rw [zero_sub']
    rfl
  | B + 1, i + 1 => by
    show dp B (tr i) = tr ((i + 1) - (B + 1))
    rw [sub_succ', dp_trS B i]

theorem stay (B : Nat) (v : Nat -> Nat -> Bool) : forall (c s i : Nat), i < B ->
    itW B c (s, i) = (s, i)
  | 0, _, _, _ => rfl
  | c + 1, s, i, h => by
    show itW B c (stW B (s, i)) = (s, i)
    unfold stW
    cases Nat.decLe B i with
    | isTrue h' => exact absurd (Nat.lt_of_lt_of_le h h') (Nat.lt_irrefl _)
    | isFalse _ => exact stay B v c s i h

theorem walk_lt (B : Nat) (v : Nat -> Nat -> Bool) (s c i : Nat) (h : i < B) : walk B v s (c + 1) i = v s i := by
  show (match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)) = v s i
  cases Nat.decLt i B with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem walk_ge (B : Nat) (v : Nat -> Nat -> Bool) (s c i : Nat) (h : Not (i < B)) :
    walk B v s (c + 1) i = walk B v (s + 1) c (i - B) := by
  show (match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)) = _
  cases Nat.decLt i B with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem wv_lt (B : Nat) (v : Nat -> Nat -> Bool) (lim : Nat) (p : Nat × Nat) (h1 : p.2 < B) (h2 : p.1 < lim) :
    wv B v lim p = v p.1 p.2 := by
  unfold wv
  cases Nat.decLt p.2 B with
  | isTrue _ =>
    show (match Nat.decLt p.1 lim with | isTrue _ => v p.1 p.2 | isFalse _ => false) = v p.1 p.2
    cases Nat.decLt p.1 lim with
    | isTrue _ => rfl
    | isFalse h' => exact absurd h2 h'
  | isFalse h' => exact absurd h1 h'

theorem wv_nlim (B : Nat) (v : Nat -> Nat -> Bool) (lim : Nat) (p : Nat × Nat) (h : Not (p.1 < lim)) :
    wv B v lim p = false := by
  unfold wv
  cases Nat.decLt p.2 B with
  | isTrue _ =>
    show (match Nat.decLt p.1 lim with | isTrue _ => v p.1 p.2 | isFalse _ => false) = false
    cases Nat.decLt p.1 lim with
    | isTrue h' => exact absurd h' h
    | isFalse _ => rfl
  | isFalse _ => rfl

theorem stW_lt (B s i : Nat) (h : i < B) : stW B (s, i) = (s, i) := by
  unfold stW
  cases Nat.decLe B i with
  | isTrue h' => exact absurd (Nat.lt_of_lt_of_le h h') (Nat.lt_irrefl _)
  | isFalse _ => rfl

theorem stW_ge (B s i : Nat) (h : Not (i < B)) : stW B (s, i) = (s + 1, i - B) := by
  unfold stW
  cases Nat.decLe B i with
  | isTrue _ => rfl
  | isFalse h' => exact absurd (Nat.le_of_not_lt h) h'

theorem walk_itW (B : Nat) (v : Nat -> Nat -> Bool) : forall (c s i : Nat),
    walk B v s c i = wv B v (s + c) (itW B c (s, i))
  | 0, s, i => (wv_nlim B v s (s, i) (Nat.lt_irrefl s)).symm
  | c + 1, s, i => by
    show walk B v s (c + 1) i = wv B v (s + (c + 1)) (itW B c (stW B (s, i)))
    cases Nat.decLt i B with
    | isTrue h =>
      rw [walk_lt B v s c i h, stW_lt B s i h, stay B v c s i h]
      exact (wv_lt B v _ (s, i) h (Nat.lt_add_of_pos_right (Nat.succ_pos c))).symm
    | isFalse h =>
      rw [walk_ge B v s c i h, stW_ge B s i h, walk_itW B v c (s + 1) (i - B)]
      have e2 : s + 1 + c = s + (c + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 c]
      rw [e2]

/-- The step on strings: enc (tr s) (enc (tr i) (tr B)). -/
def gW (st : List Bool) : List Bool :=
  selE (enc (fldT 0 st ++ [true]) (enc (dp (sEkT 2 st).length (fldT 1 st)) (sEkT 2 st))) st
    (sEkT 2 st).length (fldT 1 st).length

theorem rdW (s i B : Nat) : fldT 0 (enc (tr s) (enc (tr i) (tr B))) = tr s /\
    fldT 1 (enc (tr s) (enc (tr i) (tr B))) = tr i /\ sEkT 2 (enc (tr s) (enc (tr i) (tr B))) = tr B := by
  refine And.intro (fldT_enc0 _ _) (And.intro ?_ ?_)
  · rw [fldT_encS, fldT_enc0]
  · rw [sEkT_encS, sEkT_encS]
    rfl

theorem tr_snoc : forall s : Nat, tr s ++ [true] = tr (s + 1)
  | 0 => rfl
  | s + 1 => congrArg (List.cons true) (tr_snoc s)

theorem gW_val (s i B : Nat) : gW (enc (tr s) (enc (tr i) (tr B))) =
    enc (tr (stW B (s, i)).1) (enc (tr (stW B (s, i)).2) (tr B)) := by
  have ⟨r0, r1, r2⟩ := rdW s i B
  unfold gW
  rw [r0, r1, r2, Found.Owf147.tr_len, Found.Owf147.tr_len, tr_snoc, dp_trS]
  unfold stW
  cases Nat.decLe B i with
  | isTrue h => exact sel_le _ _ B i h
  | isFalse h => exact sel_gt _ _ B i (Nat.lt_of_not_le h)

theorem iterW (B : Nat) : forall (c s i : Nat), iterL gW c (enc (tr s) (enc (tr i) (tr B))) =
    enc (tr (itW B c (s, i)).1) (enc (tr (itW B c (s, i)).2) (tr B))
  | 0, _, _ => rfl
  | c + 1, s, i => by
    show iterL gW c (gW (enc (tr s) (enc (tr i) (tr B)))) = _
    rw [gW_val]
    exact iterW B c (stW B (s, i)).1 (stW B (s, i)).2

theorem sub_le' : forall (i B : Nat), i - B <= i
  | i, 0 => Nat.le_refl i
  | 0, B + 1 => by rw [zero_sub']; exact Nat.le_refl 0
  | i + 1, B + 1 => by rw [sub_succ']; exact Nat.le_trans (sub_le' i B) (Nat.le_succ i)

theorem itW_le (B : Nat) : forall (c s i : Nat), (itW B c (s, i)).1 <= s + c /\ (itW B c (s, i)).2 <= i
  | 0, s, i => And.intro (Nat.le_refl _) (Nat.le_refl _)
  | c + 1, s, i => by
    show (itW B c (stW B (s, i))).1 <= s + (c + 1) /\ (itW B c (stW B (s, i))).2 <= i
    unfold stW
    cases Nat.decLe B i with
    | isTrue _ =>
      have ⟨h1, h2⟩ := itW_le B c (s + 1) (i - B)
      refine And.intro (Nat.le_trans h1 (Nat.le_of_eq ?_)) (Nat.le_trans h2 (sub_le' i B))
      rw [Nat.add_assoc, Nat.add_comm 1 c]
    | isFalse _ =>
      have ⟨h1, h2⟩ := itW_le B c s i
      exact And.intro (Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_succ c) s)) h2

theorem cf_gW : CompF (fun _ => True) gW := by
  have c0 := cf_fldT 0
  have c1 := cf_fldT 1
  have c2 := cf_sEkT 2
  have cS : CompF (fun _ => True) (fun st => fldT 0 st ++ [true]) :=
    Found.Owf274.cf_app2 _ _ _ c0 (Found.Owf274.cf_one _)
  have cB : CompF (fun _ => True) (fun st => tr (sEkT 2 st).length) := Found.Pnp1023.cf_lenOf _ _ c2
  have cI : CompF (fun _ => True) (fun st => tr (fldT 1 st).length) := Found.Pnp1023.cf_lenOf _ _ c1
  have cD : CompF (fun _ => True) (fun st => dp (sEkT 2 st).length (fldT 1 st)) :=
    Found.Owf275.cf_dp2 _ _ _ cB c1 (fun st => (sEkT 2 st).length) (fun _ _ => rfl)
  have cX := Found.Owf274.cf_cons2 _ _ _ cS (Found.Owf274.cf_cons2 _ _ _ cD c2)
  exact Found.Owf283.cf_selS _ _ _ (fun st => (sEkT 2 st).length) (fun st => (fldT 1 st).length) cX (cf_id _) cB cI

theorem cf_itW (R : List Bool -> Prop) (cf ifn Bf : List Bool -> Nat) (cc : CompF R (fun z => tr (cf z)))
    (ci : CompF R (fun z => tr (ifn z))) (cb : CompF R (fun z => tr (Bf z))) (P : PE)
    (hb : forall z, R z -> cf z + ifn z + Bf z <= pe P z.length) :
    CompF R (fun z => iterL gW (cf z) (enc (tr 0) (enc (tr (ifn z)) (tr (Bf z))))) := by
  have cX : CompF R (fun z => enc (tr 0) (enc (tr (ifn z)) (tr (Bf z)))) :=
    Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil R) (Found.Owf274.cf_cons2 _ _ _ ci cb)
  exact Found.Owf229.cf_iterG R (fun _ => True) gW _ (fun z => tr (cf z)) cf cf_gW cX cc (fun _ _ => rfl)
    (.add (.mul (.c 2) P) (.c 4)) (fun z hz j hj => by
      refine And.intro True.intro ?_
      rw [iterW, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
      have ⟨h1, h2⟩ := itW_le (Bf z) j 0 (ifn z)
      rw [Nat.zero_add] at h1
      have h1' : (itW (Bf z) j (0, ifn z)).1 <= cf z := Nat.le_trans h1 (Nat.le_of_lt hj)
      have hP := hb z hz
      have s1 : (itW (Bf z) j (0, ifn z)).1 + (itW (Bf z) j (0, ifn z)).1 + 2 +
          ((itW (Bf z) j (0, ifn z)).2 + (itW (Bf z) j (0, ifn z)).2 + 2 + Bf z) <=
          cf z + cf z + 2 + (ifn z + ifn z + 2 + Bf z) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1' h1') 2)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2) (Bf z))
      have e : cf z + cf z + 2 + (ifn z + ifn z + 2 + Bf z) + Bf z = 2 * (cf z + ifn z + Bf z) + 4 := by lib_nat
      have s2 : cf z + cf z + 2 + (ifn z + ifn z + 2 + Bf z) <= 2 * (cf z + ifn z + Bf z) + 4 := by
        rw [<- e]
        exact Nat.le_add_right _ _
      exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hP) 4)))

end Found.Pnp2189

#print axioms Found.Pnp2189.walk
#print axioms Found.Pnp2189.wv
#print axioms Found.Pnp2189.stW
#print axioms Found.Pnp2189.itW
#print axioms Found.Pnp2189.zero_sub'
#print axioms Found.Pnp2189.sub_succ'
#print axioms Found.Pnp2189.dp_trS
#print axioms Found.Pnp2189.stay
#print axioms Found.Pnp2189.walk_lt
#print axioms Found.Pnp2189.walk_ge
#print axioms Found.Pnp2189.wv_lt
#print axioms Found.Pnp2189.wv_nlim
#print axioms Found.Pnp2189.stW_lt
#print axioms Found.Pnp2189.stW_ge
#print axioms Found.Pnp2189.walk_itW
#print axioms Found.Pnp2189.gW
#print axioms Found.Pnp2189.rdW
#print axioms Found.Pnp2189.tr_snoc
#print axioms Found.Pnp2189.gW_val
#print axioms Found.Pnp2189.iterW
#print axioms Found.Pnp2189.sub_le'
#print axioms Found.Pnp2189.itW_le
#print axioms Found.Pnp2189.cf_gW
#print axioms Found.Pnp2189.cf_itW
