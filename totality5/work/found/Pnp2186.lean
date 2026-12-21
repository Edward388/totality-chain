/-
  T330 piece 2186. found/Pnp2186 -- the Horner value of the advice-bit checker is computed (4th cell, hNo
  step H4: evI ta tm i0 x (cfIL i0 i1 z) of totality4 lib/acc/AccChkLBb).

  lkI, evI, cfI, cfIL are copies of the definitions in AccChkLBb (getI for getL). The context of the
  fold is cE uA uM N x i0 i1 = enc uA (enc uM (enc (tr N) (enc (tr x) (enc (tr i0) (enc (tr i1) []))))),
  where uA and uM are the input from the addition and multiplication table on. The step hE reads one
  coefficient bit b and the value so far and returns the unary value lkAt uA (cfI b) (lkAt uM x acc);
  it is computed (cf_hE) and never longer than its context (hE_le). Folding the reversed bits
  (foldC over rvO z []) is the right fold rfE (fold_rev), and when lkAt reads the tables
  (hA, hM: lkAt = lkI below N) whose entries stay below N, the right fold is evI (rf_evI).
    * getI, lkI, evI, cfI, cfIL, len_unE1, len_fET, len_fldT, cxE, selI, hE, cf_hE, hE_le, rfE, fold_rev,
      evE, cf_evE, evE_rf, sel_val, hE_val, rf_evI.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2185

namespace Found.Pnp2186

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF unE cf_comp cf_ext cf_id cf_mono)
open Found.Pnp261 (fET fET_val fET_enc cf_fET)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp2183 (lkAt cf_lkAt)
open Found.Pnp2184 (rvO cf_revT revT revT_val)
open Found.Pnp2185 (foldC cf_foldC)
open Found.Owf308 (lead cf_lead)

def getI {T : Type} (z : T) : List T -> Nat -> T
  | [], _ => z
  | a :: l, i => match i with
    | 0 => a
    | i + 1 => getI z l i

def lkI (T : List (List Nat)) (a b : Nat) : Nat := getI 0 (getI [] T a) b

def evI (ta tm : List (List Nat)) (i0 x : Nat) : List Nat -> Nat
  | [] => i0
  | c :: p => lkI ta c (lkI tm x (evI ta tm i0 x p))

def cfI (i0 i1 : Nat) (b : Bool) : Nat := match b with
  | true => i1
  | false => i0

def cfIL (i0 i1 : Nat) : List Bool -> List Nat
  | [] => []
  | b :: z => cfI i0 i1 b :: cfIL i0 i1 z

theorem len_unE1 : forall z : List Bool, (unE z).1.length <= z.length
  | [] => Nat.le_refl _
  | [_] => Nat.zero_le _
  | true :: _ :: _ => Nat.zero_le _
  | false :: _ :: r => Nat.succ_le_succ (Nat.le_trans (len_unE1 r) (Nat.le_succ _))

theorem len_fET (z : List Bool) : (fET z).length <= z.length := by
  rw [fET_val]
  exact len_unE1 z

theorem len_fldT (k : Nat) (z : List Bool) : (fldT k z).length <= z.length :=
  Nat.le_trans (len_fET _) (Found.Pnp2182.len_sEkT k z)

/-- The context of a fold step. -/
def cxE (y : List Bool) : List Bool := fldT 0 y

/-- The coefficient index of the bit of a fold step: i0 for false, i1 for true. -/
def selI (y : List Bool) : Nat := (fET (sEkT (lead (sEkT 2 y)) (sEkT 4 (cxE y)))).length

def hE (y : List Bool) : List Bool :=
  tr (lkAt 0 (fldT 2 (cxE y)).length (selI y)
    (lkAt 0 (fldT 2 (cxE y)).length (fldT 3 (cxE y)).length (fldT 1 y).length (fldT 1 (cxE y))) (fldT 0 (cxE y)))

theorem cf_fc (k : Nat) : CompF (fun _ => True) (fun y => fldT k (cxE y)) :=
  cf_comp _ (fun _ => True) _ (fldT k) (cf_fldT 0) (cf_fldT k) (fun _ _ => True.intro)

theorem cf_hE : CompF (fun _ => True) hE := by
  have bnd : forall (k : Nat) (y : List Bool), (fldT k (cxE y)).length <= pe .x y.length := fun k y =>
    Nat.le_trans (len_fldT k _) (len_fldT 0 y)
  have cN : CompF (fun _ => True) (fun y => tr (fldT 2 (cxE y)).length) := Found.Pnp1023.cf_lenOf _ _ (cf_fc 2)
  have cX : CompF (fun _ => True) (fun y => tr (fldT 3 (cxE y)).length) := Found.Pnp1023.cf_lenOf _ _ (cf_fc 3)
  have cAc : CompF (fun _ => True) (fun y => tr (fldT 1 y).length) := Found.Pnp1023.cf_lenOf _ _ (cf_fldT 1)
  have cIn := cf_lkAt (fun _ => True) 0 (fun y => fldT 1 (cxE y)) (fun y => (fldT 2 (cxE y)).length)
    (fun y => (fldT 3 (cxE y)).length) (fun y => (fldT 1 y).length) (cf_fc 1) cN cX cAc .x (fun y _ => bnd 1 y)
  have cP : CompF (fun _ => True) (fun y => sEkT 4 (cxE y)) :=
    cf_comp _ (fun _ => True) _ (sEkT 4) (cf_fldT 0) (cf_sEkT 4) (fun _ _ => True.intro)
  have cW : CompF (fun _ => True) (fun y => tr (lead (sEkT 2 y))) :=
    cf_comp _ (fun _ => True) _ (fun w => tr (lead w)) (cf_sEkT 2) (cf_lead _) (fun _ _ => True.intro)
  have cSel0 := Found.Pnp2182.cf_fldV (fun _ => True) (fun y => sEkT 4 (cxE y)) _ (fun y => lead (sEkT 2 y)) cP cW
    (fun _ _ => rfl) .x (fun y _ => Nat.le_trans (Found.Pnp2182.len_sEkT 4 _) (len_fldT 0 y))
  have cSel : CompF (fun _ => True) (fun y => tr (selI y)) := Found.Pnp1023.cf_lenOf _ _ cSel0
  exact cf_lkAt (fun _ => True) 0 (fun y => fldT 0 (cxE y)) (fun y => (fldT 2 (cxE y)).length) selI
    (fun y => lkAt 0 (fldT 2 (cxE y)).length (fldT 3 (cxE y)).length (fldT 1 y).length (fldT 1 (cxE y)))
    (cf_fc 0) cN cSel cIn .x (fun y _ => bnd 0 y)

theorem hE_le (x y w : List Bool) : (hE (enc x (enc y w))).length <= x.length := by
  unfold hE
  rw [Found.Owf147.tr_len]
  unfold lkAt
  have e : cxE (enc x (enc y w)) = x := fldT_enc0 x _
  rw [e]
  exact Nat.le_trans (len_fET _) (Nat.le_trans (Found.Pnp2182.len_sEkT _ _) (len_fldT 0 x))

def rfE (h : List Bool -> List Bool) (c a : List Bool) : List Bool -> List Bool
  | [] => a
  | b :: z => h (enc c (enc (rfE h c a z) [b]))

theorem fold_rev (h : List Bool -> List Bool) (c a : List Bool) : forall (z l : List Bool),
    foldC h c a (rvO z l) = foldC h c (rfE h c a z) l
  | [], _ => rfl
  | b :: z, l => fold_rev h c a z (b :: l)

/-- The computed Horner value: fold the reversed bits. -/
def evE (c a z : List Bool) : List Bool := foldC hE c a (revT z)

theorem evE_rf (c a z : List Bool) : evE c a z = rfE hE c a z := by
  unfold evE
  rw [revT_val, fold_rev]
  rfl

theorem cf_evE (R : List Bool -> Prop) (c0 a0 z0 : List Bool -> List Bool) (cc : CompF R c0) (ca : CompF R a0)
    (cz : CompF R z0) (B : PE) (ha : forall z, R z -> (a0 z).length <= (c0 z).length)
    (hb : forall z, R z -> (z0 z).length + (c0 z).length <= pe B z.length) :
    CompF R (fun z => evE (c0 z) (a0 z) (z0 z)) := by
  have cr : CompF R (fun z => revT (z0 z)) := cf_comp R (fun _ => True) z0 revT cz cf_revT (fun _ _ => True.intro)
  exact cf_foldC R hE cf_hE hE_le a0 (fun z => revT (z0 z)) c0 ca cr cc B ha (fun z hz => by
    rw [revT_val, Found.Pnp2184.len_rvO]
    exact hb z hz)

/-- The context string. -/
def cE (uA uM : List Bool) (N x i0 i1 : Nat) : List Bool :=
  enc uA (enc uM (enc (tr N) (enc (tr x) (enc (tr i0) (enc (tr i1) [])))))

theorem sel_val (uA uM : List Bool) (N x i0 i1 : Nat) (A : List Bool) (b : Bool) :
    selI (enc (cE uA uM N x i0 i1) (enc A [b])) = cfI i0 i1 b := by
  unfold selI cxE
  rw [fldT_enc0, sEkT_encS, sEkT_encS]
  show (fET (sEkT (lead [b]) (sEkT 4 (cE uA uM N x i0 i1)))).length = cfI i0 i1 b
  unfold cE
  rw [sEkT_encS, sEkT_encS, sEkT_encS, sEkT_encS]
  cases b with
  | false =>
    show (fET (enc (tr i0) (enc (tr i1) []))).length = i0
    rw [fET_enc, Found.Owf147.tr_len]
  | true =>
    show (fET (sEkT 1 (enc (tr i0) (enc (tr i1) [])))).length = i1
    rw [sEkT_encS]
    show (fET (enc (tr i1) [])).length = i1
    rw [fET_enc, Found.Owf147.tr_len]

theorem hE_val (uA uM : List Bool) (N x i0 i1 : Nat) (A : List Bool) (b : Bool) :
    hE (enc (cE uA uM N x i0 i1) (enc A [b])) = tr (lkAt 0 N (cfI i0 i1 b) (lkAt 0 N x A.length uM) uA) := by
  have e0 : cxE (enc (cE uA uM N x i0 i1) (enc A [b])) = cE uA uM N x i0 i1 := fldT_enc0 _ _
  have s := sel_val uA uM N x i0 i1 A b
  have f0 : fldT 0 (cE uA uM N x i0 i1) = uA := fldT_enc0 _ _
  have f1 : fldT 1 (cE uA uM N x i0 i1) = uM := by unfold cE; rw [fldT_encS, fldT_enc0]
  have f2 : fldT 2 (cE uA uM N x i0 i1) = tr N := by unfold cE; rw [fldT_encS, fldT_encS, fldT_enc0]
  have f3 : fldT 3 (cE uA uM N x i0 i1) = tr x := by unfold cE; rw [fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  have fa : fldT 1 (enc (cE uA uM N x i0 i1) (enc A [b])) = A := by rw [fldT_encS, fldT_enc0]
  unfold hE
  rw [s, e0, f0, f1, f2, f3, fa, Found.Owf147.tr_len, Found.Owf147.tr_len]

theorem rf_evI (uA uM : List Bool) (N x i0 i1 : Nat) (ta tm : List (List Nat))
    (hA : forall a b, a < N -> b < N -> lkAt 0 N a b uA = lkI ta a b)
    (hM : forall a b, a < N -> b < N -> lkAt 0 N a b uM = lkI tm a b)
    (hTA : forall a b, a < N -> b < N -> lkI ta a b < N) (hTM : forall a b, a < N -> b < N -> lkI tm a b < N)
    (hx : x < N) (h0 : i0 < N) (h1 : i1 < N) : forall z : List Bool,
    (rfE hE (cE uA uM N x i0 i1) (tr i0) z).length = evI ta tm i0 x (cfIL i0 i1 z) /\
      evI ta tm i0 x (cfIL i0 i1 z) < N
  | [] => And.intro (Found.Owf147.tr_len i0) h0
  | b :: z => by
    have ⟨ih1, ih2⟩ := rf_evI uA uM N x i0 i1 ta tm hA hM hTA hTM hx h0 h1 z
    have hb : cfI i0 i1 b < N := by cases b with | false => exact h0 | true => exact h1
    show (hE (enc (cE uA uM N x i0 i1) (enc (rfE hE (cE uA uM N x i0 i1) (tr i0) z) [b]))).length =
      lkI ta (cfI i0 i1 b) (lkI tm x (evI ta tm i0 x (cfIL i0 i1 z))) /\
      lkI ta (cfI i0 i1 b) (lkI tm x (evI ta tm i0 x (cfIL i0 i1 z))) < N
    rw [hE_val, Found.Owf147.tr_len, ih1, hM x _ hx ih2, hA _ _ hb (hTM x _ hx ih2)]
    exact And.intro rfl (hTA _ _ hb (hTM x _ hx ih2))

end Found.Pnp2186

#print axioms Found.Pnp2186.getI
#print axioms Found.Pnp2186.lkI
#print axioms Found.Pnp2186.evI
#print axioms Found.Pnp2186.cfI
#print axioms Found.Pnp2186.cfIL
#print axioms Found.Pnp2186.len_unE1
#print axioms Found.Pnp2186.len_fET
#print axioms Found.Pnp2186.len_fldT
#print axioms Found.Pnp2186.cxE
#print axioms Found.Pnp2186.selI
#print axioms Found.Pnp2186.hE
#print axioms Found.Pnp2186.cf_fc
#print axioms Found.Pnp2186.cf_hE
#print axioms Found.Pnp2186.hE_le
#print axioms Found.Pnp2186.rfE
#print axioms Found.Pnp2186.fold_rev
#print axioms Found.Pnp2186.evE
#print axioms Found.Pnp2186.evE_rf
#print axioms Found.Pnp2186.cf_evE
#print axioms Found.Pnp2186.cE
#print axioms Found.Pnp2186.sel_val
#print axioms Found.Pnp2186.hE_val
#print axioms Found.Pnp2186.rf_evI
