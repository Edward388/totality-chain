/-
  T330 generated piece Sl3559 (gen_seedless.py from found/Pnp3559, seedless count of Pnp3613/Pnp3614). found/Sl3559 -- H67 route (i), step 8f-5b-4g: the final query from the end state of the scan.
  The query field of the scan state is qF n L m C (the numbers n + 1, L, m and the pair chain C). From the end state
  the map fq writes the honest PrefL input of the gap argument: the pair list grows by the reported point with its
  table bit (pairs_snoc, pchain_snoc, qps_snoc), and fq of the end state is pIn n L (Qps f (ps ++ [p])) [] L for the
  reported point p when its bit is f p (fq_qps). fq is computed on every string (cf_fq), so under NP_RM in P_RM
  (kept as a theorem hypothesis, never an axiom) the final answer PrefL (fq z) is a test (pref_bf).
    * pairs_snoc, pchain_snoc, qps_snoc (len_snoc from Pnp1852), qF, fq, fq_val, fq_qps, cf_fq, pref_bf.
  CIC dependence: none.
-/
import found.Sl3558
import found.Pnp2762
import found.Pnp2946
import found.Pnp3035
import found.Pnp1852
import found.Pnp3614
namespace Found.Sl3559
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (BF cf_sel)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Sl3385 (fS cf_fS sel_cond)
open Found.Owf305 (bitv)
open Found.Pnp3555 (scS resP resB)
open Found.Sl3557 (stF fS_stF)
open Found.Sl3558 (encSt)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2762 (Qps)

theorem pairs_snoc (f : List Bool -> Bool) : forall (l : List (List Bool)) (y : List Bool),
    Found.Pnp2673.pairsOf f (l ++ [y]) = Found.Pnp2673.pairsOf f l ++ [(y, f y)]
  | [], _ => rfl
  | a :: l, y => congrArg (fun t => (a, f a) :: t) (pairs_snoc f l y)

theorem pchain_snoc : forall (P : List (Prod (List Bool) Bool)) (p : Prod (List Bool) Bool),
    Found.Pnp2629.pchain (P ++ [p]) = Found.Pnp2629.pchain P ++ enc (enc p.1 [p.2]) []
  | [], p => by
    show enc (enc p.1 [p.2]) [] = enc (enc p.1 [p.2]) []
    rfl
  | q :: P, p => by
    show enc (enc q.1 [q.2]) (Found.Pnp2629.pchain (P ++ [p])) = enc (enc q.1 [q.2]) (Found.Pnp2629.pchain P) ++ enc (enc p.1 [p.2]) []
    rw [pchain_snoc P p, Found.Pnp2192.enc_app]

/-- **the query grows by one pair.** -/
theorem qps_snoc (f : List Bool -> Bool) (ps : List (List Bool)) (y : List Bool) :
    Qps f (ps ++ [y]) = enc (true :: tr (Found.Pnp2673.pairsOf f ps).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ps) ++ enc (enc y [f y]) []) := by
  unfold Qps
  rw [pairs_snoc, pchain_snoc, Found.Pnp1852.len_snoc]
  rfl

/-- the query field of the scan state. -/
def qF (n L m : Nat) (C : List Bool) : List Bool := enc (tr (n + 1)) (enc (tr L) (enc (tr m) (enc C [])))

section
variable (dd : List Bool)
def qq (k : Nat) (z : List Bool) : List Bool := fldT k (fS 6 z)
def ptF (z : List Bool) : List Bool := selE dd (fS 3 z) (fS 2 z).length 0
def btF (z : List Bool) : List Bool := selE (fS 5 z) (fS 4 z) (fS 2 z).length 0
/-- **the final query from the end state.** -/
def fq (z : List Bool) : List Bool :=
  enc (qq 1 z) (enc (enc (qq 0 z) (enc (qq 1 z) (enc (true :: qq 2 z) (qq 3 z ++ enc (enc (ptF dd z) (btF z)) [])))) (enc [] []))
end

theorem qF_fld (n L m : Nat) (C : List Bool) :
    fldT 0 (qF n L m C) = tr (n + 1) /\ fldT 1 (qF n L m C) = tr L /\ fldT 2 (qF n L m C) = tr m /\
    fldT 3 (qF n L m C) = C :=
  ⟨fldT_enc0 _ _, (fldT_encS 0 _ _).trans (fldT_enc0 _ _),
    (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)),
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))⟩

/-- **its value on the end state.** -/
theorem fq_val (dd : List Bool) (u : List Bool) (n L m : Nat) (C : List Bool)
    (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) :
    fq dd (false :: encSt u (qF n L m C) t) =
      pIn n L (enc (true :: tr m) (C ++ enc (enc (resP dd t.1) [resB t.1]) [])) [] L := by
  obtain ⟨⟨fnd, pp, b1, b2⟩, yy⟩ := t
  have h := fS_stF false u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C)
  have q := qF_fld n L m C
  have hp : ptF dd (false :: encSt u (qF n L m C) ((fnd, pp, b1, b2), yy)) = resP dd (fnd, pp, b1, b2) := by
    unfold ptF
    show selE dd (fS 3 (false :: stF u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C)))
      (fS 2 (false :: stF u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C))).length 0 = resP dd (fnd, pp, b1, b2)
    rw [h.2.2.1, h.2.2.2.1, Found.Pnp23.tr_len, sel_cond]
    cases fnd <;> rfl
  have hb : btF (false :: encSt u (qF n L m C) ((fnd, pp, b1, b2), yy)) = [resB (fnd, pp, b1, b2)] := by
    unfold btF
    show selE (fS 5 (false :: stF u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C)))
      (fS 4 (false :: stF u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C)))
      (fS 2 (false :: stF u yy (tr (bitv fnd)) pp [b1] [b2] (qF n L m C))).length 0 = [resB (fnd, pp, b1, b2)]
    rw [h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, Found.Pnp23.tr_len, sel_cond]
    cases fnd <;> rfl
  have h6 : fS 6 (false :: encSt u (qF n L m C) ((fnd, pp, b1, b2), yy)) = qF n L m C := h.2.2.2.2.2.2
  unfold fq qq
  rw [hp, hb, h6, q.1, q.2.1, q.2.2.1, q.2.2.2]
  rfl

/-- **on the scan of the gap argument, fq is the honest final query.** -/
theorem fq_qps (dd : List Bool) (u : List Bool) (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool))
    (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) (hb : resB t.1 = f (resP dd t.1)) :
    fq dd (false :: encSt u (qF n L (Found.Pnp2673.pairsOf f ps).length (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ps))) t) =
      pIn n L (Qps f (ps ++ [resP dd t.1])) [] L := by
  rw [fq_val, qps_snoc, hb]

/-- **fq is computed on every string.** -/
theorem cf_fq (dd : List Bool) : CompF Found.Pnp267.T (fq dd) := by
  have m := fun (i : Nat) => cf_fS i
  have cq := fun (k : Nat) => Found.Pnp3127.cf_c (fS 6) (fldT k) (m 6) (cf_fldT k)
  have c0 : CompF Found.Pnp267.T (fun _ => tr 0) := Found.Pnp271.cf_const _ (tr 0)
  have cF2 := cf_lenOf _ (fS 2) (m 2)
  have cP : CompF Found.Pnp267.T (ptF dd) :=
    cf_sel _ (fun _ => dd) (fS 3) (fun z => (fS 2 z).length) (fun _ => 0) (Found.Pnp271.cf_const _ dd) (m 3) cF2 c0
  have cB : CompF Found.Pnp267.T btF :=
    cf_sel _ (fS 5) (fS 4) (fun z => (fS 2 z).length) (fun _ => 0) (m 5) (m 4) cF2 c0
  have cN := Found.Owf222.cf_nil Found.Pnp267.T
  have cE : CompF Found.Pnp267.T (fun z => enc (enc (ptF dd z) (btF z)) []) :=
    cf_cons2 _ _ _ (cf_cons2 _ _ _ cP cB) cN
  have cA : CompF Found.Pnp267.T (fun z => qq 3 z ++ enc (enc (ptF dd z) (btF z)) []) :=
    Found.Owf274.cf_app2 _ _ _ (cq 3) cE
  have c2 : CompF Found.Pnp267.T (fun z => true :: qq 2 z) := Found.Pnp2946.cf_cons1 _ (cq 2)
  exact cf_cons2 _ _ _ (cq 1) (cf_cons2 _ _ _ (cf_cons2 _ _ _ (cq 0) (cf_cons2 _ _ _ (cq 1) (cf_cons2 _ _ _ c2 cA)))
    (cf_cons2 _ _ _ cN cN))

/-- **under NP_RM in P_RM the final answer is a test.** -/
theorem pref_bf (hp : Found.Pnp3035.NPinP) (dd : List Bool) : BF Found.Pnp267.T (fun z => PrefL (fq dd z)) :=
  match hp PrefL Found.Pnp2761.np_PrefL with
  | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec PrefL D e hD (fq dd) (cf_fq dd)

end Found.Sl3559

#print axioms Found.Sl3559.pairs_snoc
#print axioms Found.Sl3559.pchain_snoc
#print axioms Found.Sl3559.qps_snoc
#print axioms Found.Sl3559.qF_fld
#print axioms Found.Sl3559.fq_val
#print axioms Found.Sl3559.fq_qps
#print axioms Found.Sl3559.cf_fq
#print axioms Found.Sl3559.pref_bf
