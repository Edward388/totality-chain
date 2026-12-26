/-
  T330 piece 3001. found/Pnp3001 -- cell 3, step C3-7 (s3, TL6d): the computed size from value bounds alone.
  VB V tm r says that every value met in the evaluation of tm (results of all subterms, in all recursion rounds) has a
  code of length at most V. bdep is the binder depth of a term. Then the computed size tsz of Pnp2985 is at most E
  whenever V <= E and |envCode r| + bdep tm (2V + 2) <= E (tsz_of_VB): the environments inside the binders only
  add values of size at most V. So size bounds for TL programs reduce to bounds on the values they compute.
    * bdep, VB, vb_res, hm, ext1, ext2, ext3, vcN_succ, vcN_lt, enc_l', enc_r', bz, le_l, mr1, mr2, tsz_of_VB.
  CIC dependence: none.
-/
import found.Pnp3000
namespace Found.Pnp3001
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2975 (mx mx_le le_mxl le_mxr)
open Found.Pnp2985 (bdz tsz)
open Found.Pnp2999 (cvN_len env_len)

/-- the binder depth. -/
def bdep : {G : List Ty} -> {t : Ty} -> Tm G t -> Nat
  | _, _, .var _ => 0
  | _, _, .zero => 0
  | _, _, .succ n => bdep n
  | _, _, .tt => 0
  | _, _, .ff => 0
  | _, _, .ite c x y => mx (bdep c) (mx (bdep x) (bdep y))
  | _, _, .nil => 0
  | _, _, .cons a l => mx (bdep a) (bdep l)
  | _, _, .pair a l => mx (bdep a) (bdep l)
  | _, _, .fst p => bdep p
  | _, _, .snd p => bdep p
  | _, _, .lett a tm => mx (bdep a) (bdep tm + 1)
  | _, _, .natcase n z s => mx (bdep n) (mx (bdep z) (bdep s + 1))
  | _, _, .listcase l z s => mx (bdep l) (mx (bdep z) (bdep s + 2))
  | _, _, .natrec n z s => mx (bdep n) (mx (bdep z) (bdep s + 2))
  | _, _, .listrec l z s => mx (bdep l) (mx (bdep z) (bdep s + 3))

/-- every value met in the evaluation has code length at most V. -/
def VB (V : Nat) : {G : List Ty} -> {t : Ty} -> Tm G t -> Env G -> Prop
  | _, t, .var v, r => (cV (vc t (den (.var v) r))).length <= V
  | _, _, .zero, r => (cV (vc .nat (den (G := _) .zero r))).length <= V
  | _, _, .succ n, r => (cV (vc .nat (den (.succ n) r))).length <= V /\ VB V n r
  | _, _, .tt, r => (cV (vc .bool (den (G := _) .tt r))).length <= V
  | _, _, .ff, r => (cV (vc .bool (den (G := _) .ff r))).length <= V
  | _, t, .ite c x y, r => (cV (vc t (den (.ite c x y) r))).length <= V /\ VB V c r /\ VB V x r /\ VB V y r
  | _, .list a, .nil, r => (cV (vc (.list a) (den (G := _) (Tm.nil (t := a)) r))).length <= V
  | _, .list t, .cons a l, r => (cV (vc (.list t) (den (.cons a l) r))).length <= V /\ VB V a r /\ VB V l r
  | _, .prod t1 t2, .pair a l, r => (cV (vc (.prod t1 t2) (den (.pair a l) r))).length <= V /\ VB V a r /\ VB V l r
  | _, t, .fst p, r => (cV (vc t (den (.fst p) r))).length <= V /\ VB V p r
  | _, t, .snd p, r => (cV (vc t (den (.snd p) r))).length <= V /\ VB V p r
  | _, t, .lett a tm, r => (cV (vc t (den (.lett a tm) r))).length <= V /\ VB V a r /\ VB V tm (.cons (den a r) r)
  | _, t, .natcase n z s, r => (cV (vc t (den (.natcase n z s) r))).length <= V /\ VB V n r /\ VB V z r /\
      (forall i : Nat, Nat.succ i = den n r -> VB V s (.cons i r))
  | _, t, .listcase (a := a) l z s, r => (cV (vc t (den (.listcase l z s) r))).length <= V /\ VB V l r /\ VB V z r /\
      (forall (x : Ty.D a) (tl : List (Ty.D a)), x :: tl = den l r -> VB V s (.cons x (.cons tl r)))
  | _, t, .natrec n z s, r => (cV (vc t (den (.natrec n z s) r))).length <= V /\ VB V n r /\ VB V z r /\
      (forall j : Nat, Nat.lt j (den n r) -> VB V s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)))
  | _, t, .listrec (a := _a) l z s, r => (cV (vc t (den (.listrec l z s) r))).length <= V /\ VB V l r /\ VB V z r /\
      lrec True (fun x tl q => q /\ VB V s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
        (.cons x (.cons tl r)))) (den l r)

theorem vb_res (V : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G), VB V tm r -> (cV (vc t (den tm r))).length <= V
  | _, _, .var _, _, h => h
  | _, _, .zero, _, h => h
  | _, _, .succ _, _, h => h.1
  | _, _, .tt, _, h => h
  | _, _, .ff, _, h => h
  | _, _, .ite _ _ _, _, h => h.1
  | _, _, .nil, _, h => h
  | _, _, .cons _ _, _, h => h.1
  | _, _, .pair _ _, _, h => h.1
  | _, _, .fst _, _, h => h.1
  | _, _, .snd _, _, h => h.1
  | _, _, .lett _ _, _, h => h.1
  | _, _, .natcase _ _ _, _, h => h.1
  | _, _, .listcase _ _ _, _, h => h.1
  | _, _, .natrec _ _ _, _, h => h.1
  | _, _, .listrec _ _ _, _, h => h.1

section
variable (V E : Nat)

theorem hm {G : List Ty} (r : Env G) (a b : Nat) (hab : a <= b) (h : (cV (envCode r)).length + b * (V + V + 2) <= E) :
    (cV (envCode r)).length + a * (V + V + 2) <= E :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _) h

theorem ext1 {G : List Ty} {t : Ty} (x : Ty.D t) (r : Env G) (b : Nat) (hx : (cV (vc t x)).length <= V)
    (h : (cV (envCode r)).length + (b + 1) * (V + V + 2) <= E) :
    (cV (envCode (Env.cons x r))).length + b * (V + V + 2) <= E := by
  rw [env_len]
  have e : (cV (envCode r)).length + (b + 1) * (V + V + 2) = (V + V + 2 + (cV (envCode r)).length) + b * (V + V + 2) := by
    generalize (cV (envCode r)).length = R
    lib_nat
  rw [e] at h
  refine Nat.le_trans ?_ h
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) _) _

theorem ext2 {G : List Ty} {t1 t2 : Ty} (x : Ty.D t1) (y : Ty.D t2) (r : Env G) (b : Nat) (hx : (cV (vc t1 x)).length <= V)
    (hy : (cV (vc t2 y)).length <= V) (h : (cV (envCode r)).length + (b + 2) * (V + V + 2) <= E) :
    (cV (envCode (Env.cons x (Env.cons y r)))).length + b * (V + V + 2) <= E :=
  ext1 V E x _ b hx (ext1 V E y r (b + 1) hy h)

theorem ext3 {G : List Ty} {t1 t2 t3 : Ty} (x : Ty.D t1) (y : Ty.D t2) (w : Ty.D t3) (r : Env G) (b : Nat)
    (hx : (cV (vc t1 x)).length <= V) (hy : (cV (vc t2 y)).length <= V) (hw : (cV (vc t3 w)).length <= V)
    (h : (cV (envCode r)).length + (b + 3) * (V + V + 2) <= E) :
    (cV (envCode (Env.cons x (Env.cons y (Env.cons w r))))).length + b * (V + V + 2) <= E :=
  ext1 V E x _ b hx (ext2 V E y w r (b + 1) hy hw h)

end

theorem vcN_succ (i V : Nat) (h : (cV (vc .nat (Nat.succ i))).length <= V) : (cV (vc .nat i)).length <= V := by
  have h' : 6 * (i + 1) + 2 <= V := by rw [← cvN_len]; exact h
  rw [show (cV (vc .nat i)).length = 6 * i + 2 from cvN_len i]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ i)) 2) h'

theorem vcN_lt (j n V : Nat) (hj : j < n) (h : (cV (vc .nat n)).length <= V) : (cV (vc .nat j)).length <= V := by
  have h' : 6 * n + 2 <= V := by rw [← cvN_len]; exact h
  rw [show (cV (vc .nat j)).length = 6 * j + 2 from cvN_len j]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hj)) 2) h'

theorem enc_l' (x y : List Bool) : x.length <= (Found.Pnp4.enc x y).length := Found.Pnp2977.enc_l x y
theorem enc_r' (x y : List Bool) : y.length <= (Found.Pnp4.enc x y).length := Found.Pnp2977.enc_r x y

theorem bz {G : List Ty} {t : Ty} (V E : Nat) (r : Env G) (v : Ty.D t) (hV : V <= E) (hr : (cV (envCode r)).length <= E)
    (h : (cV (vc t v)).length <= V) : bdz (envCode r) (vc t v) <= E := mx_le _ _ _ hr (Nat.le_trans h hV)

theorem le_l {a b c : Nat} (h : a <= mx b c) : a <= mx (mx b c) 0 := Nat.le_trans h (le_mxl _ _)

theorem mr1 (a b c : Nat) : b <= mx a (mx b c) := Nat.le_trans (le_mxl b c) (le_mxr a _)
theorem mr2 (a b c : Nat) : c <= mx a (mx b c) := Nat.le_trans (le_mxr b c) (le_mxr a _)

/-- **the computed size from value bounds.** -/
theorem tsz_of_VB (V : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G) (E : Nat), V <= E ->
    (cV (envCode r)).length + bdep tm * (V + V + 2) <= E -> VB V tm r -> tsz tm r <= E
  | _, _, .var _, r, E, hV, hE, h => bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h
  | _, _, .zero, r, E, hV, hE, h => bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h
  | _, _, .succ n, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_succ_le E n r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1) (tsz_of_VB V n r E hV hE h.2)
  | _, _, .tt, r, E, hV, hE, h => bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h
  | _, _, .ff, r, E, hV, hE, h => bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h
  | _, _, .ite c x y, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_ite_le E c x y r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1)
      (tsz_of_VB V c r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (tsz_of_VB V x r E hV (hm V E r _ _ (mr1 _ _ _) hE) h.2.2.1)
      (tsz_of_VB V y r E hV (hm V E r _ _ (mr2 _ _ _) hE) h.2.2.2)
  | _, _, .nil, r, E, hV, hE, h => bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h
  | _, _, .cons a l, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_cons_le E a l r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1)
      (tsz_of_VB V a r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1) (tsz_of_VB V l r E hV (hm V E r _ _ (le_mxr _ _) hE) h.2.2)
  | _, _, .pair a l, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_pair_le E a l r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1)
      (tsz_of_VB V a r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1) (tsz_of_VB V l r E hV (hm V E r _ _ (le_mxr _ _) hE) h.2.2)
  | _, _, .fst p, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_fst_le E p r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1) (tsz_of_VB V p r E hV hE h.2)
  | _, _, .snd p, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_snd_le E p r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1) (tsz_of_VB V p r E hV hE h.2)
  | _, _, .lett a tm, r, E, hV, hE, h =>
    Found.Pnp2998.tsz_lett_le E a tm r (bz V E r _ hV (Nat.le_trans (Nat.le_add_right _ _) hE) h.1)
      (tsz_of_VB V a r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (tsz_of_VB V tm _ E hV (ext1 V E (den a r) r _ (vb_res V a r h.2.1) (hm V E r _ _ (le_mxr _ _) hE)) h.2.2)
  | _, _, .natcase n z s, r, E, hV, hE, h => by
    have hr : (cV (envCode r)).length <= E := Nat.le_trans (Nat.le_add_right _ _) hE
    have hs1 : (cV (envCode r)).length + (bdep s + 1) * (V + V + 2) <= E := hm V E r _ _ (mr2 _ _ _) hE
    refine mx_le _ _ _ (bz V E r _ hV hr h.1) (mx_le _ _ _ (tsz_of_VB V n r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (mx_le _ _ _ (Nat.le_trans (Nat.le_add_right _ _) (ext1 V E (t := Ty.nat) (den n r) r 0 (vb_res V n r h.2.1)
        (hm V E r _ _ (Nat.succ_le_succ (Nat.zero_le _)) hs1))) ?_))
    have key : forall m : Nat, m = den n r -> ncase (tsz z r) (fun i => tsz s (.cons i r)) m <= E := by
      intro m hmn
      cases m with
      | zero => exact tsz_of_VB V z r E hV (hm V E r _ _ (mr1 _ _ _) hE) h.2.2.1
      | succ i =>
        have hi : (cV (vcN (Nat.succ i))).length <= V :=
          Eq.mpr (congrArg (fun m => (cV (vcN m)).length <= V) hmn) (vb_res V n r h.2.1)
        exact tsz_of_VB V s (.cons i r) E hV (ext1 V E (t := Ty.nat) i r _ (vcN_succ i V hi) hs1) (h.2.2.2 i hmn)
    exact key _ rfl
  | _, _, .listcase (a := a) l z s, r, E, hV, hE, h => by
    have hr : (cV (envCode r)).length <= E := Nat.le_trans (Nat.le_add_right _ _) hE
    have hs2 : (cV (envCode r)).length + (bdep s + 2) * (V + V + 2) <= E := hm V E r _ _ (mr2 _ _ _) hE
    refine mx_le _ _ _ (bz V E r _ hV hr h.1) (mx_le _ _ _ (tsz_of_VB V l r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (mx_le _ _ _ (Nat.le_trans (Nat.le_add_right _ _) (ext1 V E (den l r) r 0 (vb_res V l r h.2.1)
        (hm V E r _ _ (Nat.succ_le_succ (Nat.zero_le _)) hs2))) ?_))
    have key : forall m : List (Ty.D a), m = den l r -> lcase (tsz z r) (fun x tl => tsz s (.cons x (.cons tl r))) m <= E := by
      intro m hmn
      cases m with
      | nil => exact tsz_of_VB V z r E hV (hm V E r _ _ (mr1 _ _ _) hE) h.2.2.1
      | cons x tl =>
        have hu : (cV (vc (.list a) (x :: tl))).length <= V := by rw [hmn]; exact vb_res V l r h.2.1
        exact tsz_of_VB V s _ E hV (ext2 V E (t1 := a) (t2 := Ty.list a) x tl r _ (Nat.le_trans (enc_l' _ _) hu) (Nat.le_trans (enc_r' _ _) hu) hs2) (h.2.2.2 x tl hmn)
    exact key _ rfl
  | _, t, .natrec n z s, r, E, hV, hE, h => by
    have hr : (cV (envCode r)).length <= E := Nat.le_trans (Nat.le_add_right _ _) hE
    have hs2 : (cV (envCode r)).length + (bdep s + 2) * (V + V + 2) <= E := hm V E r _ _ (mr2 _ _ _) hE
    have acc : forall j : Nat, j <= den n r ->
        (cV (vc t (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j))).length <= V := by
      intro j
      induction j with
      | zero => intro _; exact vb_res V z r h.2.2.1
      | succ j _ => intro hj; exact vb_res V s _ (h.2.2.2 j hj)
    exact Found.Pnp2998.tsz_natrec_le E n z s r (bz V E r _ hV hr h.1) (tsz_of_VB V n r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (Nat.le_trans (Nat.le_add_right _ _) (ext1 V E (t := Ty.nat) (den n r) r 0 (vb_res V n r h.2.1)
        (hm V E r _ _ (Nat.succ_le_succ (Nat.zero_le _)) (hm V E r _ _ (Nat.le_add_left 2 _) hs2))))
      (tsz_of_VB V z r E hV (hm V E r _ _ (mr1 _ _ _) hE) h.2.2.1)
      (fun j hj => tsz_of_VB V s _ E hV (ext2 V E _ (t2 := Ty.nat) j r _ (acc j (Nat.le_of_lt hj)) (vcN_lt j _ V hj (vb_res V n r h.2.1)) hs2)
        (h.2.2.2 j hj))
  | _, t, .listrec (a := a) l z s, r, E, hV, hE, h => by
    have hr : (cV (envCode r)).length <= E := Nat.le_trans (Nat.le_add_right _ _) hE
    have hs3 : (cV (envCode r)).length + (bdep s + 3) * (V + V + 2) <= E := hm V E r _ _ (mr2 _ _ _) hE
    have inner : forall u : List (Ty.D a), (cV (vc (.list a) u)).length <= V ->
        lrec True (fun x tl q => q /\ VB V s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
          (.cons x (.cons tl r)))) u ->
        (cV (vc t (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) u))).length <= V /\
        lrec True (fun x tl q => q /\ tsz s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
          (.cons x (.cons tl r))) <= E) u := by
      intro u
      induction u with
      | nil => intro _ _; exact ⟨vb_res V z r h.2.2.1, True.intro⟩
      | cons x tl ih =>
        intro hu hc
        have ht := ih (Nat.le_trans (enc_r' _ _) hu) hc.1
        exact ⟨vb_res V s _ hc.2, ht.2, tsz_of_VB V s _ E hV
          (ext3 V E (t2 := a) (t3 := Ty.list a) _ x tl r _ ht.1 (Nat.le_trans (enc_l' _ _) hu) (Nat.le_trans (enc_r' _ _) hu) hs3) hc.2⟩
    exact Found.Pnp2998.tsz_listrec_le E l z s r (bz V E r _ hV hr h.1) (tsz_of_VB V l r E hV (hm V E r _ _ (le_mxl _ _) hE) h.2.1)
      (Nat.le_trans (Nat.le_add_right _ _) (ext1 V E (den l r) r 0 (vb_res V l r h.2.1)
        (hm V E r _ _ (Nat.succ_le_succ (Nat.zero_le _)) (hm V E r _ _ (Nat.le_add_left 3 _) hs3))))
      (tsz_of_VB V z r E hV (hm V E r _ _ (mr1 _ _ _) hE) h.2.2.1)
      (inner (den l r) (vb_res V l r h.2.1) h.2.2.2).2

end Found.Pnp3001

#print axioms Found.Pnp3001.vb_res
#print axioms Found.Pnp3001.hm
#print axioms Found.Pnp3001.ext1
#print axioms Found.Pnp3001.ext2
#print axioms Found.Pnp3001.ext3
#print axioms Found.Pnp3001.vcN_succ
#print axioms Found.Pnp3001.vcN_lt
#print axioms Found.Pnp3001.enc_l'
#print axioms Found.Pnp3001.enc_r'
#print axioms Found.Pnp3001.bz
#print axioms Found.Pnp3001.le_l
#print axioms Found.Pnp3001.mr1
#print axioms Found.Pnp3001.mr2
#print axioms Found.Pnp3001.tsz_of_VB
