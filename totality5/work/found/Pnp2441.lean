/-
  T330 piece 2441. found/Pnp2441 -- all k layers of LF in polynomial time (item (iv), step (c)).

  gO replaces the current layer cur of the state stL [] cur (ctx tab t) by layF of it. Starting from the leaves xs
  with |xs| = t^k, k steps of gO leave evL (tabF tab) t k xs (evO_val). The current layer never grows (lay_le), so the
  outer loop on the input enc (tr k) (stL [] xs (ctx tab t)) is computed (cf_outer, cf_iterG with the bound |q|).
    * gO, Cc_st, gO_st, lay_le, evO_val, RO, outer, cf_gO, cf_outer.
  CIC dependence: none.
-/
import found.Pnp2440

namespace Found.Pnp2441

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_id)
open Found.Owf221 (IsE3 cf_third)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_cons2)
open Found.Pnp2435 (tabF)
open Found.Pnp2437 (layR evL len_layR)
open Found.Pnp2439 (ctx stL Rr Cc gL pj)
open Found.Pnp2440 (RL layF lay_val iter_gen cf_layF)

def gO (w : List Bool) : List Bool := stL [] (layF w) (Cc w)

theorem gO_st (cur tab : List Bool) (t : Nat) :
    gO (stL [] cur (ctx tab t)) = stL [] (layF (stL [] cur (ctx tab t))) (ctx tab t) := by
  show stL [] (layF (stL [] cur (ctx tab t))) (Cc (stL [] cur (ctx tab t))) = _
  rw [(pj [] cur tab t).2.2.1]

theorem lay_le (cur tab : List Bool) (t : Nat) : (layF (stL [] cur (ctx tab t))).length <= cur.length := by
  show (fE (iterL gL (Rr (stL [] cur (ctx tab t))).length (stL [] cur (ctx tab t)))).length <= cur.length
  rw [(pj [] cur tab t).2.1]
  obtain ⟨o', r', e, h1, _⟩ := iter_gen tab t cur.length [] cur
  rw [e, (pj o' r' tab t).1]
  refine Nat.le_trans h1 ?_
  show 0 + cur.length <= cur.length
  rw [Nat.zero_add]
  exact Nat.le_refl _

theorem evO_val (tab : List Bool) (t : Nat) (ht : 1 <= t) (hT : tab.length = pow2 t) : forall (k : Nat) (xs : List Bool),
    xs.length = t ^ k -> iterL gO k (stL [] xs (ctx tab t)) = stL [] (evL (tabF tab) t k xs) (ctx tab t)
  | 0, _, _ => rfl
  | k + 1, xs, hx => by
    show iterL gO k (gO (stL [] xs (ctx tab t))) = stL [] (evL (tabF tab) t k (layR (tabF tab) t (t ^ k) xs)) (ctx tab t)
    rw [gO_st, lay_val tab t (t ^ k) xs ht hT hx]
    exact evO_val tab t ht hT k _ (len_layR _ t (t ^ k) xs)

/-- The inputs of the outer loop. -/
def RO (q : List Bool) : Prop :=
  Exists fun k => Exists fun cur => Exists fun tab => Exists fun t =>
    q = enc (tr k) (stL [] cur (ctx tab t)) /\ tab.length = pow2 t

def outer (q : List Bool) : List Bool := iterL gO (fE q).length (sE q)

theorem cf_gO : CompF RL gO := by
  have h3 : forall z, RL z -> IsE3 z := fun z ⟨r, tab, t, e, _⟩ => ⟨[], r, ctx tab t, [], e⟩
  have cC : CompF RL Cc := cf_ext RL _ Cc (cf_mono IsE3 RL _ cf_third h3) (fun _ _ => rfl)
  exact cf_ext RL _ gO (cf_cons2 RL _ _ (cf_nil RL) (cf_cons2 RL _ _ cf_layF (cf_cons2 RL _ _ cC (cf_nil RL))))
    (fun _ _ => rfl)

theorem it_st (tab : List Bool) (t : Nat) : forall (i : Nat) (cur : List Bool), Exists fun cur' =>
    iterL gO i (stL [] cur (ctx tab t)) = stL [] cur' (ctx tab t) /\ cur'.length <= cur.length
  | 0, cur => ⟨cur, rfl, Nat.le_refl _⟩
  | i + 1, cur => by
    obtain ⟨c2, e, h⟩ := it_st tab t i (layF (stL [] cur (ctx tab t)))
    refine ⟨c2, ?_, Nat.le_trans h (lay_le cur tab t)⟩
    show iterL gO i (gO (stL [] cur (ctx tab t))) = _
    rw [gO_st]
    exact e

theorem enc_l (x x' y : List Bool) (h : x.length <= x'.length) : (enc x y).length <= (enc x' y).length := by
  rw [enc_len, enc_len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) _

theorem enc_r (x y y' : List Bool) (h : y.length <= y'.length) : (enc x y).length <= (enc x y').length := by
  rw [enc_len, enc_len]
  exact Nat.add_le_add_left h _

theorem st_le (a b c : List Bool) (h : a.length <= b.length) : (stL [] a c).length <= (stL [] b c).length :=
  enc_r [] _ _ (enc_l a b _ h)

theorem cf_outer : CompF RO outer := by
  have hE : forall q, RO q -> IsE q := fun q ⟨k, cur, tab, t, e, _⟩ => ⟨tr k, _, e⟩
  have cF : CompF RO fE := cf_mono IsE RO fE cf_fst hE
  have cS : CompF RO sE := cf_mono IsE RO sE Found.Owf219.cf_drop hE
  refine Found.Owf229.cf_iterG RO RL gO sE fE (fun q => (fE q).length) cf_gO cS cF ?_ .x ?_
  · intro q hq
    have ⟨k, cur, tab, t, e, _⟩ := hq
    rw [e, fE_enc, tr_len]
  · intro q hq i _
    have ⟨k, cur, tab, t, e, hT⟩ := hq
    rw [e, sE_enc]
    obtain ⟨c2, e2, h⟩ := it_st tab t i cur
    rw [e2]
    refine ⟨⟨c2, tab, t, rfl, hT⟩, ?_⟩
    show (stL [] c2 (ctx tab t)).length <= (enc (tr k) (stL [] cur (ctx tab t))).length
    refine Nat.le_trans (st_le c2 cur _ h) ?_
    rw [enc_len (tr k)]
    exact Nat.le_add_left _ _

end Found.Pnp2441

#print axioms Found.Pnp2441.gO_st
#print axioms Found.Pnp2441.lay_le
#print axioms Found.Pnp2441.evO_val
#print axioms Found.Pnp2441.cf_gO
#print axioms Found.Pnp2441.it_st
#print axioms Found.Pnp2441.enc_l
#print axioms Found.Pnp2441.enc_r
#print axioms Found.Pnp2441.st_le
#print axioms Found.Pnp2441.cf_outer
