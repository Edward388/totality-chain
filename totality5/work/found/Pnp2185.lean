/-
  T330 piece 2185. found/Pnp2185 -- a left fold with a context is computed (4th cell, hNo step H4: the
  Horner value evI and the block walk of the advice-bit checker are folds over a list of bits, with the
  input as context).

  foldC h c a r folds the bits of r into a, one bit b at a time by a := h (enc c (enc a [b])). The
  step gF h on states enc a (enc r c) does one such fold step (gF_cons); |r| steps give the fold
  (iterF). When h never returns a string longer than its context, every state stays shorter than
  three times |r| + |c| plus four (fold_inv), so the fold is computed (cf_foldC).
    * foldC, gF, gF_cons, gF_nil, iterF, fold_inv, cf_gF, bnd3, cf_foldC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2184

namespace Found.Pnp2185

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)

def foldC (h : List Bool -> List Bool) (c : List Bool) : List Bool -> List Bool -> List Bool
  | a, [] => a
  | a, b :: r => foldC h c (h (enc c (enc a [b]))) r

def gF (h : List Bool -> List Bool) (s : List Bool) : List Bool :=
  enc (h (enc (sEkT 2 s) (enc (fldT 0 s) (tk 1 (fldT 1 s))))) (enc (dp 1 (fldT 1 s)) (sEkT 2 s))

theorem rd0 (a r c : List Bool) : fldT 0 (enc a (enc r c)) = a := fldT_enc0 a _

theorem rd1 (a r c : List Bool) : fldT 1 (enc a (enc r c)) = r := by
  rw [fldT_encS, fldT_enc0]

theorem rd2 (a r c : List Bool) : sEkT 2 (enc a (enc r c)) = c := by
  rw [sEkT_encS, sEkT_encS]
  rfl

theorem gF_cons (h : List Bool -> List Bool) (a : List Bool) (b : Bool) (r c : List Bool) :
    gF h (enc a (enc (b :: r) c)) = enc (h (enc c (enc a [b]))) (enc r c) := by
  unfold gF
  rw [rd0, rd1, rd2]
  cases r with
  | nil => rfl
  | cons _ _ => rfl

theorem gF_nil (h : List Bool -> List Bool) (a c : List Bool) :
    gF h (enc a (enc [] c)) = enc (h (enc c (enc a []))) (enc [] c) := by
  unfold gF
  rw [rd0, rd1, rd2]
  rfl

theorem iterF (h : List Bool -> List Bool) (c : List Bool) : forall (r a : List Bool),
    iterL (gF h) r.length (enc a (enc r c)) = enc (foldC h c a r) (enc [] c)
  | [], _ => rfl
  | b :: r, a => by
    show iterL (gF h) r.length (gF h (enc a (enc (b :: r) c))) = _
    rw [gF_cons]
    exact iterF h c r _

theorem fold_inv (h : List Bool -> List Bool) (hh : forall x y w : List Bool, (h (enc x (enc y w))).length <= x.length)
    (c : List Bool) : forall (i : Nat) (a r : List Bool), a.length <= c.length ->
    Exists fun a' => Exists fun r' => iterL (gF h) i (enc a (enc r c)) = enc a' (enc r' c) /\
      a'.length <= c.length /\ r'.length <= r.length
  | 0, a, r, ha => Exists.intro a (Exists.intro r (And.intro rfl (And.intro ha (Nat.le_refl _))))
  | i + 1, a, [], _ => by
    show Exists fun a' => Exists fun r' => iterL (gF h) i (gF h (enc a (enc [] c))) = _ /\ _
    rw [gF_nil]
    exact fold_inv h hh c i _ [] (hh c a [])
  | i + 1, a, b :: r, _ => by
    show Exists fun a' => Exists fun r' => iterL (gF h) i (gF h (enc a (enc (b :: r) c))) = _ /\ _
    rw [gF_cons]
    have ⟨a', r', h1, h2, h3⟩ := fold_inv h hh c i _ r (hh c a [b])
    exact Exists.intro a' (Exists.intro r' (And.intro h1 (And.intro h2 (Nat.le_trans h3 (Nat.le_succ _)))))

theorem cf_gF (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h) : CompF (fun _ => True) (gF h) := by
  have c0 := cf_fldT 0
  have c1 := cf_fldT 1
  have c2 := cf_sEkT 2
  have cT : CompF (fun _ => True) (fun s => tk 1 (fldT 1 s)) :=
    Found.Owf275.cf_tk2 _ (fun _ => tr 1) _ (Found.Owf274.cf_one _) c1 (fun _ => 1) (fun _ _ => rfl)
  have cD : CompF (fun _ => True) (fun s => dp 1 (fldT 1 s)) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ (Found.Owf274.cf_one _) c1 (fun _ => 1) (fun _ _ => rfl)
  have cIn : CompF (fun _ => True) (fun s => enc (sEkT 2 s) (enc (fldT 0 s) (tk 1 (fldT 1 s)))) :=
    Found.Owf274.cf_cons2 _ _ _ c2 (Found.Owf274.cf_cons2 _ _ _ c0 cT)
  have cH : CompF (fun _ => True) (fun s => h (enc (sEkT 2 s) (enc (fldT 0 s) (tk 1 (fldT 1 s))))) :=
    cf_comp _ _ _ h cIn ch (fun _ _ => True.intro)
  exact Found.Owf274.cf_cons2 _ _ _ cH (Found.Owf274.cf_cons2 _ _ _ cD c2)

theorem bnd3 (r c a' r' P : Nat) (ha : a' <= c) (hr : r' <= r) (hP : r + c <= P) :
    a' + a' + 2 + (r' + r' + 2 + c) <= 3 * P + 4 := by
  have s1 : a' + a' + 2 + (r' + r' + 2 + c) <= c + c + 2 + (r + r + 2 + c) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hr hr) 2) c)
  have e : c + c + 2 + (r + r + 2 + c) + r = 3 * (r + c) + 4 := by lib_nat
  have s2 : c + c + 2 + (r + r + 2 + c) <= 3 * (r + c) + 4 := by
    rw [<- e]
    exact Nat.le_add_right _ _
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hP) 4))

theorem cf_foldC (R : List Bool -> Prop) (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h)
    (hh : forall x y w : List Bool, (h (enc x (enc y w))).length <= x.length)
    (a0 r0 c0 : List Bool -> List Bool) (ca : CompF R a0) (cr : CompF R r0) (cc : CompF R c0) (B : PE)
    (ha : forall z, R z -> (a0 z).length <= (c0 z).length)
    (hb : forall z, R z -> (r0 z).length + (c0 z).length <= pe B z.length) :
    CompF R (fun z => foldC h (c0 z) (a0 z) (r0 z)) := by
  have cX : CompF R (fun z => enc (a0 z) (enc (r0 z) (c0 z))) :=
    Found.Owf274.cf_cons2 _ _ _ ca (Found.Owf274.cf_cons2 _ _ _ cr cc)
  have cJ : CompF R (fun z => tr (r0 z).length) := Found.Pnp1023.cf_lenOf R r0 cr
  have cI := Found.Owf229.cf_iterG R (fun _ => True) (gF h) (fun z => enc (a0 z) (enc (r0 z) (c0 z)))
    (fun z => tr (r0 z).length) (fun z => (r0 z).length) (cf_gF h ch) cX cJ (fun _ _ => rfl)
    (.add (.mul (.c 3) B) (.c 4)) (fun z hz i _ => by
      have ⟨a', r', h1, h2, h3⟩ := fold_inv h hh (c0 z) i (a0 z) (r0 z) (ha z hz)
      refine And.intro True.intro ?_
      rw [h1, Found.Owf140.enc_len, Found.Owf140.enc_len]
      exact bnd3 _ _ _ _ _ h2 h3 (hb z hz))
  have cF : CompF R (fun z => fldT 0 (iterL (gF h) (r0 z).length (enc (a0 z) (enc (r0 z) (c0 z))))) :=
    cf_comp R (fun _ => True) _ (fldT 0) cI (cf_fldT 0) (fun _ _ => True.intro)
  exact cf_ext R _ _ cF (fun z _ => by rw [iterF, rd0])

end Found.Pnp2185

#print axioms Found.Pnp2185.foldC
#print axioms Found.Pnp2185.gF
#print axioms Found.Pnp2185.rd0
#print axioms Found.Pnp2185.rd1
#print axioms Found.Pnp2185.rd2
#print axioms Found.Pnp2185.gF_cons
#print axioms Found.Pnp2185.gF_nil
#print axioms Found.Pnp2185.iterF
#print axioms Found.Pnp2185.fold_inv
#print axioms Found.Pnp2185.cf_gF
#print axioms Found.Pnp2185.bnd3
#print axioms Found.Pnp2185.cf_foldC
