/-
  T330 piece 2689. found/Pnp2689 -- H67 path (i), piece K6d-13r: the listing step as an NP prefix question.
  After the rounds at most one circuit code is consistent with f on the points met (Pnp2687.approx_oneL); the
  listing step needs that code. PreL asks whether a prefix u extends, by k more bits, to a code in CdW n L L f q:
  good, of length L and right on the pairs of q (the block test pB of Pnp2673 applied to u ++ w). PreL is in NP_RM
  (np_PreL), and on the honest input pIn u k n L (Qof f q) it is exactly that question (pre_iff). Asking it for
  u ++ [false] and u ++ [true] bit by bit finds the code when there is one: under NP_RM in P/poly the listing step,
  too, is done by polynomial-size circuits.
    * pfx, ctx, body, cf_body, kk, V, PreL, np_PreL, pIn, len_pIn, body_val, pre_iff.
  CIC dependence: none.
-/
import found.Pnp2688
namespace Found.Pnp2689
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1049 (T)
open Found.Pnp2673 (pB)
open Found.Pnp2665 (CdW)
open Found.Pnp2679 (Qof)

def pfx (X : List Bool) : List Bool := fET (sET (fET X))
def ctx (X : List Bool) : List Bool := fET (sET (sET (fET X)))

def body (X : List Bool) : Bool := rdW (pB (fET (ctx X)) (fET (sET (ctx X))) (sET (sET (ctx X))) (pfx X ++ wR X)) 0

theorem cf_body : Found.Pnp1010.BF T body := by
  have cR : CompF T (fun X => sET (fET X)) := Found.Pnp1013.cf_fs fET sET cf_fET cf_sET
  have s2 : CompF T (fun X => sET (sET (fET X))) := Found.Pnp1013.cf_fs _ sET cR cf_sET
  have cu : CompF T pfx := Found.Pnp1013.cf_fs _ fET cR cf_fET
  have cc : CompF T ctx := Found.Pnp1013.cf_fs _ fET s2 cf_fET
  have c1 : CompF T (fun X => fET (ctx X)) := Found.Pnp1013.cf_fs _ fET cc cf_fET
  have cs : CompF T (fun X => sET (ctx X)) := Found.Pnp1013.cf_fs _ sET cc cf_sET
  have c2 : CompF T (fun X => fET (sET (ctx X))) := Found.Pnp1013.cf_fs _ fET cs cf_fET
  have c3 : CompF T (fun X => sET (sET (ctx X))) := Found.Pnp1013.cf_fs _ sET cs cf_sET
  have c4 : CompF T (fun X => pfx X ++ wR X) := Found.Owf274.cf_app2 T _ _ cu cf_wR
  have cp := Found.Pnp2673.cf_pB _ _ _ _ c1 c2 c3 c4
  have cb := Found.Pnp935.cf_rdW T _ (fun _ => tr 0) (fun _ => 0) cp (Found.Pnp271.cf_const T (tr 0)) (fun _ _ => rfl)
  refine cf_ext T _ _ cb (fun X _ => ?_)
  rfl

def kk (x : List Bool) : Nat := (fET x).length
def V : List Bool -> Bool := Found.Pnp2451.chk kk body
/-- **The prefix question.** -/
def PreL : List Bool -> Bool := Found.Pnp2449.srch V kk

theorem np_PreL : Found.Owf4.InNPrm PreL :=
  Found.Pnp2449.np_exact V kk
    (Found.Pnp2451.cf_chk kk body (cf_comp T T fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cf_body)
    (fun x w h => Found.Pnp2451.chk_len kk body x w h)

/-- The honest input: k more bits after the prefix u, the context of the block test. -/
def pIn (u : List Bool) (k n L : Nat) (Q : List Bool) : List Bool :=
  enc (tr k) (enc u (enc (enc (tr (n + 1)) (enc (tr L) Q)) []))

theorem len_pIn (u : List Bool) (k n L : Nat) (Q : List Bool) : k ≤ (pIn u k n L Q).length := by
  show k ≤ (enc (tr k) _).length
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem kk_pIn (u : List Bool) (k n L : Nat) (Q : List Bool) : kk (pIn u k n L Q) = k := by
  show (fET (enc (tr k) _)).length = k
  rw [fET_enc, Found.Owf147.tr_len]

theorem body_val (u : List Bool) (k n L : Nat) (Q W : List Bool) :
    body (enc (pIn u k n L Q) W) = rdW (pB (tr (n + 1)) (tr L) Q (u ++ W)) 0 := by
  unfold body pfx ctx pIn
  rw [fET_enc, wR_enc, sET_enc, fET_enc, sET_enc, fET_enc, fET_enc, sET_enc, fET_enc, sET_enc]

/-- **On honest inputs PreL is the prefix question.** -/
theorem pre_iff (u : List Bool) (k n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    PreL (pIn u k n L (Qof f q)) = true <-> Exists fun w : List Bool => w.length = k /\ InL (u ++ w) (CdW n L L f q) := by
  constructor
  · intro h
    obtain ⟨W, hW, hV⟩ := (Found.Pnp2449.srch_iff V kk _).mp h
    have hlen := Found.Pnp2451.chk_len kk body _ W hV
    have hb : body (enc (pIn u k n L (Qof f q)) W) = true := by
      rw [<- Found.Pnp2451.chk_val kk body _ W hlen.2 hlen.1]; exact hV
    rw [body_val] at hb
    exact ⟨W, by rw [hW, kk_pIn], (Found.Pnp2673.pB_iff n L f q (u ++ W)).mp hb⟩
  · intro h
    obtain ⟨w, hw, hin⟩ := h
    refine (Found.Pnp2449.srch_iff V kk _).mpr ⟨w, by rw [kk_pIn, hw], ?_⟩
    have h1 : w.length ≤ (pIn u k n L (Qof f q)).length := by rw [hw]; exact len_pIn _ _ _ _ _
    have h2 : w.length = kk (pIn u k n L (Qof f q)) := by rw [kk_pIn, hw]
    show Found.Pnp2451.chk kk body _ = true
    rw [Found.Pnp2451.chk_val kk body _ _ h1 h2, body_val]
    exact (Found.Pnp2673.pB_iff n L f q (u ++ w)).mpr hin

end Found.Pnp2689

#print axioms Found.Pnp2689.cf_body
#print axioms Found.Pnp2689.np_PreL
#print axioms Found.Pnp2689.len_pIn
#print axioms Found.Pnp2689.kk_pIn
#print axioms Found.Pnp2689.body_val
#print axioms Found.Pnp2689.pre_iff
