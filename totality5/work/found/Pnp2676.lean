/-
  T330 piece 2676. found/Pnp2676 -- H67 path (i), piece K6d-13j: the counter's question is an NP_RM language.
  HitL reads an input x = enc 1^(lL) R carrying 1^l, the context C = enc 1^(n+1) (enc 1^L Q) of the block test
  (Pnp2673), the dummy string D, 1^m, the seed s and the target t. Its verifier accepts a witness W of length lL
  when D hashes to t, or when the l blocks of W pass the block test (Pnp2674.blocksF) and true :: W hashes to t
  (rT of Owf20, computed by Owf224.cf_rT). HitL = srch V kk is in NP_RM (np_HitL). On honest inputs hIn, where Q lists
  the pairs (z, f z) for z in ps ++ [y] and D is the dummy string of Pnp2654, HitL is exactly the counter's question
  hitZ m (lL + 1) (SxG (CdW n L L f) l L (ps, y)) (s ++ t) whenever |s| = m (lL + 1) (hit_HitL).
  So under NP_RM in P/poly the counter of the rounds is computed by polynomial-size circuits.
    * notL, notL_val, cf_notL, hashL, cf_hashL, hash_val, bodyL, body, cf_body, kk, V, HitL, np_HitL, hIn, zs_len',
      blk_len, len_hIn, hit_HitL.
  CIC dependence: none.
-/
import found.Pnp2675
import found.Pnp2451
import found.Owf224
namespace Found.Pnp2676
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (unC)
open Found.Pnp679 (rdW)
open Found.Owf1 (beqL)
open Found.Owf305 (bitv)
open Found.Owf20 (rT)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1049 (T)
open Found.Pnp2623 (nandB cf_nandB)
open Found.Pnp2654 (zs dumL)
open Found.Pnp2671 (blocksOK)
open Found.Pnp2672 (andL andL_val band_assoc)
open Found.Pnp2673 (pB andL_gen rdW_bit bitv_tr pairsOf)
open Found.Pnp2674 (blocksF)
open Found.Pnp2665 (CdW)

def notL (a : List Bool) : List Bool := nandB [rdW a 0] (unC 0 ++ unC 0)

theorem notL_val (a : List Bool) : notL a = [!(rdW a 0)] := by
  unfold notL; cases rdW a 0 <;> rfl

theorem cf_notL (A : List Bool -> List Bool) (cA : CompF T A) : CompF T (fun s => notL (A s)) :=
  cf_nandB _ _ (Found.Pnp935.cf_rdW T A (fun _ => tr 0) (fun _ => 0) cA (Found.Pnp271.cf_const T (tr 0)) (fun _ _ => rfl))
    (Found.Pnp271.cf_const T (unC 0 ++ unC 0))

/-- The hash test: rT (|M|) w s equals t, as a bit list. -/
def hashL (M w s t : List Bool) : List Bool := tr (bitv (beqL (rT M.length w s) t))

theorem cf_hashL (M W S Tt : List Bool -> List Bool) (cM : CompF T M) (cW : CompF T W) (cS : CompF T S) (cT : CompF T Tt) :
    CompF T (fun z => hashL (M z) (W z) (S z) (Tt z)) := by
  have cIn : CompF T (fun z => enc (tr (M z).length) (enc (W z) (enc (S z) []))) :=
    Found.Owf274.cf_cons2 T _ _ (Found.Pnp1057.cf_len M cM)
      (Found.Owf274.cf_cons2 T _ _ cW (Found.Owf274.cf_cons2 T _ _ cS (Found.Pnp271.cf_const T [])))
  have cR := cf_comp T Found.Owf224.IsRT _ _ cIn Found.Owf224.cf_rT (fun z _ => ⟨_, _, _, rfl⟩)
  have cR' : CompF T (fun z => rT (M z).length (W z) (S z)) := cf_ext T _ _ cR (fun z _ => by
    show rT (M z).length (W z) (S z) = rT (Found.Owf219.fE (enc (tr (M z).length) _)).length
      (Found.Owf219.fE (Found.Owf219.sE (enc (tr (M z).length) (enc (W z) (enc (S z) [])))))
      (Found.Owf219.fE (Found.Owf219.sE (Found.Owf219.sE (enc (tr (M z).length) (enc (W z) (enc (S z) []))))))
    rw [Found.Owf219.sE_enc (tr (M z).length) (enc (W z) (enc (S z) [])), Found.Owf219.sE_enc (W z) (enc (S z) []),
      Found.Owf219.fE_enc (tr (M z).length), Found.Owf219.fE_enc (W z), Found.Owf219.fE_enc (S z), Found.Owf147.tr_len])
  exact Found.Owf310.cf_eq2 T _ _ cR' cT

theorem hash_val (M w s t : List Bool) : rdW (hashL M w s t) 0 = beqL (rT M.length w s) t := bitv_tr _

def fl (X : List Bool) : List Bool := fET (sET (fET X))
def fC (X : List Bool) : List Bool := fET (sET (sET (fET X)))
def fD (X : List Bool) : List Bool := fET (sET (sET (sET (fET X))))
def fM (X : List Bool) : List Bool := fET (sET (sET (sET (sET (fET X)))))
def fS (X : List Bool) : List Bool := fET (sET (sET (sET (sET (sET (fET X))))))
def fT (X : List Bool) : List Bool := fET (sET (sET (sET (sET (sET (sET (fET X)))))))

/-- The verifier body on X = enc x W. -/
def bodyL (X : List Bool) : List Bool :=
  notL (andL (notL (hashL (fM X) (fD X) (fS X) (fT X)))
    (notL (andL (blocksF (enc (fl X) (enc (fC X) (wR X)))) (hashL (fM X) ([true] ++ wR X) (fS X) (fT X)))))

def body (X : List Bool) : Bool := rdW (bodyL X) 0

theorem cf_body : Found.Pnp1010.BF T body := by
  have cR : CompF T (fun X => sET (fET X)) := Found.Pnp1013.cf_fs fET sET cf_fET cf_sET
  have s2 : CompF T (fun X => sET (sET (fET X))) := Found.Pnp1013.cf_fs _ sET cR cf_sET
  have s3 : CompF T (fun X => sET (sET (sET (fET X)))) := Found.Pnp1013.cf_fs _ sET s2 cf_sET
  have s4 : CompF T (fun X => sET (sET (sET (sET (fET X))))) := Found.Pnp1013.cf_fs _ sET s3 cf_sET
  have s5 : CompF T (fun X => sET (sET (sET (sET (sET (fET X)))))) := Found.Pnp1013.cf_fs _ sET s4 cf_sET
  have s6 : CompF T (fun X => sET (sET (sET (sET (sET (sET (fET X))))))) := Found.Pnp1013.cf_fs _ sET s5 cf_sET
  have cl : CompF T fl := Found.Pnp1013.cf_fs _ fET cR cf_fET
  have cC : CompF T fC := Found.Pnp1013.cf_fs _ fET s2 cf_fET
  have cD : CompF T fD := Found.Pnp1013.cf_fs _ fET s3 cf_fET
  have cM : CompF T fM := Found.Pnp1013.cf_fs _ fET s4 cf_fET
  have cS : CompF T fS := Found.Pnp1013.cf_fs _ fET s5 cf_fET
  have cT : CompF T fT := Found.Pnp1013.cf_fs _ fET s6 cf_fET
  have cB : CompF T (fun X => blocksF (enc (fl X) (enc (fC X) (wR X)))) :=
    cf_comp T T _ blocksF (Found.Owf274.cf_cons2 T _ _ cl (Found.Owf274.cf_cons2 T _ _ cC cf_wR))
      Found.Pnp2674.cf_blocksF (fun _ _ => True.intro)
  have cTW : CompF T (fun X => [true] ++ wR X) := Found.Owf274.cf_app2 T _ _ (Found.Pnp271.cf_const T [true]) cf_wR
  have cBody : CompF T bodyL :=
    cf_notL _ (Found.Pnp2672.cf_andL _ _ (cf_notL _ (cf_hashL _ _ _ _ cM cD cS cT))
      (cf_notL _ (Found.Pnp2672.cf_andL _ _ cB (cf_hashL _ _ _ _ cM cTW cS cT))))
  refine cf_ext T _ _ cBody (fun X _ => ?_)
  show [rdW (bodyL X) 0] = bodyL X
  unfold bodyL
  rw [notL_val]
  rfl

def kk (x : List Bool) : Nat := (fET x).length
def V : List Bool -> Bool := Found.Pnp2451.chk kk body
/-- **The counter's question as a language.** -/
def HitL : List Bool -> Bool := Found.Pnp2449.srch V kk

theorem np_HitL : Found.Owf4.InNPrm HitL :=
  Found.Pnp2449.np_exact V kk
    (Found.Pnp2451.cf_chk kk body (cf_comp T T fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cf_body)
    (fun x w h => Found.Pnp2451.chk_len kk body x w h)

/-- The honest input. -/
def hIn (l L n m : Nat) (Q D s t : List Bool) : List Bool :=
  enc (tr (l * L)) (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) (enc D (enc (tr m) (enc s (enc t []))))))

theorem zs_len' : forall k, (zs k).length = k := Found.Pnp2654.zs_len

theorem blk_len (p : List Bool -> Bool) (L : Nat) (hp : forall w, p w = true -> w.length = L) :
    forall (l : Nat) (W : List Bool), blocksOK p L l W = true -> W.length = l * L
  | 0, [], _ => (Nat.zero_mul L).symm
  | 0, _ :: _, h => nomatch h
  | l + 1, W, h => by
    have h' : (p (List.take L W) && blocksOK p L l (List.drop L W)) = true := h
    have e1 := hp _ (Found.Pnp2665.and_l h')
    have e2 := blk_len p L hp l _ (Found.Pnp2665.and_r h')
    have e := congrArg List.length (Found.Pnp2671.take_drop' L W)
    rw [Found.Pnp2621.len_app', e1, e2] at e
    rw [<- e, Nat.succ_mul, Nat.add_comm]

theorem len_hIn (l L n m : Nat) (Q D s t : List Bool) : l * L ≤ (hIn l L n m Q D s t).length := by
  show l * L ≤ (enc (tr (l * L)) _).length
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem body_val (l L n m : Nat) (Q D s t W : List Bool) :
    body (enc (hIn l L n m Q D s t) W) =
      (beqL (rT m D s) t || (rdW (blocksF (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) W))) 0 && beqL (rT m ([true] ++ W) s) t)) := by
  unfold body bodyL fl fC fD fM fS fT hIn
  rw [fET_enc, wR_enc, sET_enc, fET_enc, sET_enc, fET_enc, sET_enc, fET_enc, sET_enc, fET_enc, sET_enc, fET_enc,
    sET_enc, fET_enc, notL_val, rdW_bit, andL_gen, notL_val, notL_val, rdW_bit, rdW_bit, andL_gen, rdW_bit, hash_val,
    hash_val, Found.Owf147.tr_len]
  cases beqL (rT m D s) t <;> cases rdW (blocksF (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) W))) 0 <;>
    cases beqL (rT m ([true] ++ W) s) t <;> rfl

/-- **On honest inputs HitL is the counter's question.** -/
theorem hit_HitL (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool)
    (hs : s.length = m * (l * L + 1)) :
    HitL (hIn l L n m (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (pairsOf f (q.1 ++ [q.2]))))
        (false :: zs (l * L)) s t) = true <->
      Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (CdW n L L f) l L q) (s ++ t) = true := by
  let Q := enc (tr (pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (pairsOf f (q.1 ++ [q.2])))
  let p : List Bool -> Bool := fun w => rdW (pB (tr (n + 1)) (tr L) Q w) 0
  have hp : forall w, p w = true -> InL w (CdW n L L f q) := fun w h => (Found.Pnp2673.pB_iff n L f q w).mp h
  have hC : forall w, InL w (CdW n L L f q) -> p w = true /\ w.length = L := fun w h =>
    ⟨(Found.Pnp2673.pB_iff n L f q w).mpr h, Found.Pnp2665.cd_len n L L f q w h⟩
  have hiff := Found.Pnp2671.hit_iff (CdW n L L f q) L l m (l * L + 1) p hp hC (s ++ t)
  have ht : List.take (m * (l * L + 1)) (s ++ t) = s := by rw [<- hs]; exact Found.Pnp2671.take_app' s t
  have hd : List.drop (m * (l * L + 1)) (s ++ t) = t := by rw [<- hs]; exact Found.Pnp2671.drop_app' s t
  rw [ht, hd] at hiff
  refine Iff.trans ?_ hiff.symm
  have hkk : kk (hIn l L n m Q (false :: zs (l * L)) s t) = l * L := by
    show (fET (enc (tr (l * L)) _)).length = l * L
    rw [fET_enc, Found.Owf147.tr_len]
  have hbl : forall W, rdW (blocksF (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) W))) 0 = blocksOK p L l W :=
    fun W => Found.Pnp2674.blocksF_val _ _ W l L
  constructor
  · intro h
    obtain ⟨W, _, hV⟩ := (Found.Pnp2449.srch_iff V kk _).mp h
    have hlen := Found.Pnp2451.chk_len kk body _ W hV
    have hb : body (enc (hIn l L n m Q (false :: zs (l * L)) s t) W) = true := by
      rw [<- Found.Pnp2451.chk_val kk body _ W hlen.2 hlen.1]; exact hV
    rw [body_val, hbl] at hb
    cases e1 : beqL (rT m (false :: zs (l * L)) s) t with
    | true => exact Or.inl rfl
    | false =>
      rw [e1] at hb
      have hb' : (blocksOK p L l W && beqL (rT m ([true] ++ W) s) t) = true := hb
      exact Or.inr ⟨W, Found.Pnp2665.and_l hb', Found.Pnp2665.and_r hb'⟩
  · intro h
    have hpl : forall w, p w = true -> w.length = L := fun w hw => (hC w (hp w hw)).2
    cases h with
    | inl hd0 =>
      refine (Found.Pnp2449.srch_iff V kk _).mpr ⟨zs (l * L), by rw [hkk, zs_len'], ?_⟩
      have h1 : (zs (l * L)).length ≤ (hIn l L n m Q (false :: zs (l * L)) s t).length := by rw [zs_len']; exact len_hIn _ _ _ _ _ _ _ _
      have h2 : (zs (l * L)).length = kk (hIn l L n m Q (false :: zs (l * L)) s t) := by rw [hkk, zs_len']
      show Found.Pnp2451.chk kk body _ = true
      rw [Found.Pnp2451.chk_val kk body _ _ h1 h2, body_val, hd0]
      rfl
    | inr hw =>
      obtain ⟨W, hb, hh⟩ := hw
      have hWl : W.length = l * L := blk_len p L hpl l W hb
      refine (Found.Pnp2449.srch_iff V kk _).mpr ⟨W, by rw [hkk, hWl], ?_⟩
      have h1 : W.length ≤ (hIn l L n m Q (false :: zs (l * L)) s t).length := by rw [hWl]; exact len_hIn _ _ _ _ _ _ _ _
      have h2 : W.length = kk (hIn l L n m Q (false :: zs (l * L)) s t) := by rw [hkk, hWl]
      show Found.Pnp2451.chk kk body _ = true
      rw [Found.Pnp2451.chk_val kk body _ _ h1 h2, body_val, hbl, hb]
      have hh' : beqL (rT m ([true] ++ W) s) t = true := hh
      rw [hh']
      cases beqL (rT m (false :: zs (l * L)) s) t <;> rfl

end Found.Pnp2676

#print axioms Found.Pnp2676.notL_val
#print axioms Found.Pnp2676.cf_notL
#print axioms Found.Pnp2676.cf_hashL
#print axioms Found.Pnp2676.hash_val
#print axioms Found.Pnp2676.cf_body
#print axioms Found.Pnp2676.np_HitL
#print axioms Found.Pnp2676.zs_len'
#print axioms Found.Pnp2676.blk_len
#print axioms Found.Pnp2676.len_hIn
#print axioms Found.Pnp2676.body_val
#print axioms Found.Pnp2676.hit_HitL
