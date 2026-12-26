/-
  T330 piece 3127. found/Pnp3127 -- H67 route (i), MagU piece MU3c-28b-5a: the pair part of the HitL string by one
  program. The pair part of hQ (Pnp3119) is pchain (pairsOf f ys): each point with its table bit. With the table T as
  the map context and each point q given padded as enc q (tr (2^|q|)) (the input shape of Owf305.cf_val), pairQ reads
  val q by cf_val, cuts the bit with the unary drop and take of Owf275 and outputs enc (enc q [bit]) [] (cf_pairQ). The
  list map of Pnp1001 applies it to a padded list (cf_mapQ) and, when every point indexes inside T, the value is
  pchain (pairsOf (fun q => nthD T (val q)) qs) (mapQ_val; tk1_dp: the one-bit cut is [nthD T i] for i < |T|).
    * nthD, tk1_dp, PadQ, pairQ, cf_pairQ, padsQ, cat_pairs, cf_mapQ, mapQ_val.
  CIC dependence: none.
-/
import found.Pnp3125
import found.Owf305
import found.Pnp2673
import found.Pnp2629
namespace Found.Pnp3127
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf37 (tk dp)
open Found.Owf295 (val)
open Found.Owf219 (CompF cf_comp cf_mono fE sE fE_enc sE_enc)
open Found.Owf274 (cf_cons2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)

/-- the i-th bit (false outside). -/
def nthD : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthD l i

theorem tk1_dp : forall (T : List Bool) (i : Nat), i < T.length -> tk 1 (dp i T) = [nthD T i]
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | b :: l, 0, _ => by
    show tk 1 (b :: l) = [b]
    cases l with
    | nil => rfl
    | cons _ _ => rfl
  | _ :: l, i + 1, h => tk1_dp l i (Nat.lt_of_succ_lt_succ h)

/-- map elements: the table and one padded point. -/
def PadQ (e : List Bool) : Prop :=
  Exists fun T => Exists fun q : List Bool => e = enc T (enc (enc q (tr (pow2 q.length))) [])

def xE (e : List Bool) : List Bool := fET (sET e)
def qE (e : List Bool) : List Bool := fET (xE e)

/-- one point with its table bit. -/
def pairQ (e : List Bool) : List Bool :=
  enc (enc (qE e) (tk 1 (dp (val (fE (xE e))) (fET e)))) []

theorem cf_c (h1 h2 : List Bool -> List Bool) (c1 : CompF (fun _ => True) h1) (c2 : CompF (fun _ => True) h2) :
    CompF (fun _ => True) (fun z => h2 (h1 z)) :=
  cf_comp (fun _ => True) (fun _ => True) h1 h2 c1 c2 (fun _ _ => True.intro)

theorem cfT (h : List Bool -> List Bool) (c : CompF (fun _ => True) h) : CompF PadQ h :=
  cf_mono (fun _ => True) PadQ h c (fun _ _ => True.intro)

theorem xE_val (T q : List Bool) (k : Nat) : xE (enc T (enc (enc q (tr k)) [])) = enc q (tr k) := by
  unfold xE
  rw [sET_enc, fET_enc]

/-- **pairQ is one program on padded elements.** -/
theorem cf_pairQ : CompF PadQ pairQ := by
  have cx : CompF (fun _ => True) xE := cf_c sET fET cf_sET cf_fET
  have cq : CompF PadQ qE := cfT qE (cf_c xE fET cx cf_fET)
  have cv : CompF PadQ (fun e => tr (val (fE (xE e)))) :=
    cf_comp PadQ Found.Owf305.IsQ xE (fun z => tr (val (fE z))) (cfT xE cx) Found.Owf305.cf_val
      (fun e he => match he with
        | ⟨T, q, h⟩ => ⟨q, by rw [h, xE_val]⟩)
  have cd : CompF PadQ (fun e => dp (val (fE (xE e))) (fET e)) :=
    cf_dp2 PadQ _ fET cv (cfT fET cf_fET) (fun e => val (fE (xE e))) (fun _ _ => rfl)
  have ct : CompF PadQ (fun e => tk 1 (dp (val (fE (xE e))) (fET e))) :=
    cf_tk2 PadQ (fun _ => tr 1) _ (cf_one PadQ) cd (fun _ => 1) (fun _ _ => rfl)
  exact cf_cons2 PadQ _ (fun _ => []) (cf_cons2 PadQ _ _ cq ct) (Found.Owf222.cf_nil PadQ)

/-- the padded points. -/
def padsQ : List (List Bool) -> List (List Bool)
  | [] => []
  | q :: qs => enc q (tr (pow2 q.length)) :: padsQ qs

/-- every point indexes inside the table. -/
def InT (T : List Bool) : List (List Bool) -> Prop
  | [] => True
  | q :: qs => val q < T.length /\ InT T qs

theorem pairQ_val (T q : List Bool) (h : val q < T.length) :
    pairQ (enc T (enc (enc q (tr (pow2 q.length))) [])) = enc (enc q [nthD T (val q)]) [] := by
  unfold pairQ qE
  rw [xE_val, fET_enc, fE_enc, fET_enc, tk1_dp T (val q) h]

theorem cat_pairs (T : List Bool) : forall qs : List (List Bool), InT T qs ->
    catM (fun x => pairQ (enc T (enc x []))) (padsQ qs) =
      Found.Pnp2629.pchain (Found.Pnp2673.pairsOf (fun q => nthD T (val q)) qs)
  | [], _ => rfl
  | q :: qs, h => by
    show pairQ (enc T (enc (enc q (tr (pow2 q.length))) [])) ++ catM (fun x => pairQ (enc T (enc x []))) (padsQ qs) =
      enc (enc q [nthD T (val q)]) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf (fun q => nthD T (val q)) qs))
    rw [cat_pairs T qs h.2, pairQ_val T q h.1, Found.Owf318.enc_app]

/-- **the pair map is one program.** -/
theorem cf_mapQ (Bh : PE) : CompF (RM PadQ (fun _ => True) pairQ Bh) (mapR pairQ (enc [] (tr 1))) :=
  cf_mapR pairQ (enc [] (tr 1)) PadQ (fun _ => True) Bh cf_pairQ (Found.Pnp271.cf_const _ _)
    (fun c _ => ⟨c, [], rfl⟩)

/-- **its value is the pair chain of the table bits.** -/
theorem mapQ_val (T : List Bool) (qs : List (List Bool)) (h : InT T qs) :
    mapR pairQ (enc [] (tr 1)) (enc T (enc (cList (fun x => x) (padsQ qs)) [])) =
      Found.Pnp2629.pchain (Found.Pnp2673.pairsOf (fun q => nthD T (val q)) qs) :=
  (mapR_val pairQ (enc [] (tr 1)) T (padsQ qs)).trans (cat_pairs T qs h)

end Found.Pnp3127

#print axioms Found.Pnp3127.tk1_dp
#print axioms Found.Pnp3127.cf_c
#print axioms Found.Pnp3127.cfT
#print axioms Found.Pnp3127.xE_val
#print axioms Found.Pnp3127.cf_pairQ
#print axioms Found.Pnp3127.pairQ_val
#print axioms Found.Pnp3127.cat_pairs
#print axioms Found.Pnp3127.cf_mapQ
#print axioms Found.Pnp3127.mapQ_val
