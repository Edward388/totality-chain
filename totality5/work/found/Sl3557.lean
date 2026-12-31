/-
  T330 generated piece Sl3557 (gen_seedless.py from found/Pnp3557, seedless count of Pnp3613/Pnp3614). found/Sl3557 -- H67 route (i), step 8f-5b-4e: the scan step of the final phase on bit strings.
  The scan state is the string stF u y F p B D Q (the search result u, the current point y, the found flag as tr 0 or
  tr 1, the found point p, its bit [b'], the bit at d as [b''], the query code Q). The step hFs reads the table bit b
  in front, computes the vote of the circuit described by u at y with the evaluator evG (Pnp2623) and the two equality
  tests with cf_eq2 (Owf310), and selects the new fields (selE). When |u| = L the step is one step scS of Pnp3555 for the
  vote circuit toV L u (Pnp2665) together with the move y -> nxR y (hFs_val), and it is computed on every string (cf_hFs).
    * stF, fS_stF, vtF, eqV, eqD, newF, newP, newB, newD, hFs, beq_owf, beq1, hFs_val, cf_hFs.
  CIC dependence: none.
-/
import found.Sl3556
import found.Sl3436
import found.Pnp2665
import found.Owf310
import found.Pnp3614
namespace Found.Sl3557
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (cf_sel)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Pnp3384 (nxR cf_nxR)
open Found.Sl3385 (fS cf_fS sel_cond)
open Found.Owf305 (bitv)
open Found.Pnp3555 (scS)

/-- the scan state as a string. -/
def stF (u y F p B D Q : List Bool) : List Bool := enc u (enc y (enc F (enc p (enc B (enc D (enc Q []))))))

theorem fS_stF (b : Bool) (u y F p B D Q : List Bool) :
    fS 0 (b :: stF u y F p B D Q) = u /\ fS 1 (b :: stF u y F p B D Q) = y /\ fS 2 (b :: stF u y F p B D Q) = F /\
    fS 3 (b :: stF u y F p B D Q) = p /\ fS 4 (b :: stF u y F p B D Q) = B /\ fS 5 (b :: stF u y F p B D Q) = D /\
    fS 6 (b :: stF u y F p B D Q) = Q := by
  have d : dp 1 (b :: stF u y F p B D Q) = stF u y F p B D Q := Found.Pnp2188.dp1c b _
  unfold fS
  rw [d]
  exact ⟨fldT_enc0 _ _, (fldT_encS 0 _ _).trans (fldT_enc0 _ _),
    (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)),
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))),
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))),
    (fldT_encS 4 _ _).trans ((fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans
      ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))),
    (fldT_encS 5 _ _).trans ((fldT_encS 4 _ _).trans ((fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans
      ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))))⟩

section
variable (dd : List Bool)

/-- the vote of the circuit u at the current point. -/
def vtF (z : List Bool) : List Bool := Found.Pnp2623.evG (enc (fS 1 z) (fS 0 z))
/-- one if the vote equals the table bit. -/
def eqV (z : List Bool) : List Bool := tr (bitv (Found.Owf1.beqL (vtF z) (tk 1 z)))
/-- one if the current point is d. -/
def eqD (z : List Bool) : List Bool := tr (bitv (Found.Owf1.beqL (fS 1 z) dd))

def newF (z : List Bool) : List Bool := selE (selE (tr 1) [] (eqV z).length 0) (fS 2 z) (fS 2 z).length 0
def newP (z : List Bool) : List Bool := selE (selE (fS 1 z) (fS 3 z) (eqV z).length 0) (fS 3 z) (fS 2 z).length 0
def newB (z : List Bool) : List Bool := selE (selE (tk 1 z) (fS 4 z) (eqV z).length 0) (fS 4 z) (fS 2 z).length 0
def newD (z : List Bool) : List Bool := selE (fS 5 z) (tk 1 z) (eqD dd z).length 0

/-- **the scan step on strings.** -/
def hFs (z : List Bool) : List Bool :=
  enc (fS 0 z) (enc (nxR (fS 1 z)) (enc (newF z) (enc (newP z) (enc (newB z) (enc (newD dd z) (enc (fS 6 z) []))))))

end

/-- the two list equality tests agree. -/
theorem beq_owf : forall (a c : List Bool), Found.Owf1.beqL a c = Found.Pnp1293.beqL a c
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | false :: a, false :: c => beq_owf a c
  | false :: _, true :: _ => rfl
  | true :: _, false :: _ => rfl
  | true :: a, true :: c => beq_owf a c

theorem beq1 (a c : Bool) : Found.Owf1.beqL [a] [c] = Nat.beq (cond a 1 0) (cond c 1 0) := by
  cases a <;> cases c <;> rfl

theorem len_trb (e : Bool) : (tr (bitv e)).length = bitv e := tr_len _

/-- **one string step is one scan step and a move to the next point.** -/
theorem hFs_val (dd : List Bool) (L : Nat) (b : Bool) (u y p : List Bool) (fnd fb fdb : Bool) (Q : List Bool)
    (hu : u.length = L) :
    hFs dd (b :: stF u y (tr (bitv fnd)) p [fb] [fdb] Q) =
      stF u (nxR y) (tr (bitv (scS (Found.Pnp2665.toV L u) dd (fnd, p, fb, fdb) (y, b)).1))
        (scS (Found.Pnp2665.toV L u) dd (fnd, p, fb, fdb) (y, b)).2.1
        [(scS (Found.Pnp2665.toV L u) dd (fnd, p, fb, fdb) (y, b)).2.2.1]
        [(scS (Found.Pnp2665.toV L u) dd (fnd, p, fb, fdb) (y, b)).2.2.2] Q := by
  have h := fS_stF b u y (tr (bitv fnd)) p [fb] [fdb] Q
  have e : tk 1 (b :: stF u y (tr (bitv fnd)) p [fb] [fdb] Q) = [b] := Found.Pnp2188.tk1c b _
  have hv : vtF (b :: stF u y (tr (bitv fnd)) p [fb] [fdb] Q) = [Found.Pnp2600.votes y (Found.Pnp2665.toV L u)] := by
    unfold vtF
    rw [h.1, h.2.1, Found.Pnp2623.evG_val, hu]
    rfl
  have hq : (eqV (b :: stF u y (tr (bitv fnd)) p [fb] [fdb] Q)).length =
      bitv (Nat.beq (cond (Found.Pnp2600.votes y (Found.Pnp2665.toV L u)) 1 0) (cond b 1 0)) := by
    unfold eqV
    rw [hv, e, beq1, len_trb]
  have hd : (eqD dd (b :: stF u y (tr (bitv fnd)) p [fb] [fdb] Q)).length = bitv (Found.Pnp1293.beqL y dd) := by
    unfold eqD
    rw [h.2.1, beq_owf, len_trb]
  unfold hFs newF newP newB newD
  rw [hq, hd, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, e, len_trb,
    sel_cond, sel_cond, sel_cond, sel_cond, sel_cond, sel_cond, sel_cond]
  cases fnd with
  | true =>
    show _ = stF u (nxR y) (tr (bitv true)) p [fb] [cond (Found.Pnp1293.beqL y dd) b fdb] Q
    cases hb : Found.Pnp1293.beqL y dd <;> rfl
  | false =>
    cases hm : Nat.beq (cond (Found.Pnp2600.votes y (Found.Pnp2665.toV L u)) 1 0) (cond b 1 0) with
    | true =>
      have es : scS (Found.Pnp2665.toV L u) dd (false, p, fb, fdb) (y, b) = (false, p, fb, cond (Found.Pnp1293.beqL y dd) b fdb) := by
        show cond (Nat.beq (cond (Found.Pnp2600.votes y (Found.Pnp2665.toV L u)) 1 0) (cond b 1 0)) _ _ = _
        rw [hm]; rfl
      rw [es]
      cases hb : Found.Pnp1293.beqL y dd <;> rfl
    | false =>
      have es : scS (Found.Pnp2665.toV L u) dd (false, p, fb, fdb) (y, b) = (true, y, b, cond (Found.Pnp1293.beqL y dd) b fdb) := by
        show cond (Nat.beq (cond (Found.Pnp2600.votes y (Found.Pnp2665.toV L u)) 1 0) (cond b 1 0)) _ _ = _
        rw [hm]; rfl
      rw [es]
      cases hb : Found.Pnp1293.beqL y dd <;> rfl

/-- **the scan step is computed on every string.** -/
theorem cf_hFs (dd : List Bool) : CompF (fun _ => True) (hFs dd) := by
  have m := fun (i : Nat) => cf_fS i
  have c0 : CompF (fun _ => True) (fun _ => tr 0) := Found.Pnp271.cf_const _ (tr 0)
  have cT : CompF (fun _ => True) (fun z => tk 1 z) := Found.Pnp2445.cf_tkK 1 _ (cf_id _)
  have cV : CompF (fun _ => True) (vtF) :=
    cf_comp (fun _ => True) (fun _ => True) (fun z => enc (fS 1 z) (fS 0 z)) Found.Pnp2623.evG
      (cf_cons2 _ _ _ (m 1) (m 0)) Found.Pnp2623.cf_evG (fun _ _ => True.intro)
  have cE : CompF (fun _ => True) eqV := Found.Owf310.cf_eq2 _ vtF (fun z => tk 1 z) cV cT
  have cD : CompF (fun _ => True) (eqD dd) := Found.Owf310.cf_eq2 _ (fS 1) (fun _ => dd) (m 1) (Found.Pnp271.cf_const _ dd)
  have cEl := cf_lenOf _ eqV cE
  have cF2 := cf_lenOf _ (fS 2) (m 2)
  have cNF : CompF (fun _ => True) newF :=
    cf_sel _ (fun z => selE (tr 1) [] (eqV z).length 0) (fS 2) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fun _ => tr 1) (fun _ => []) (fun z => (eqV z).length) (fun _ => 0) (Found.Pnp271.cf_const _ (tr 1))
        (Found.Pnp271.cf_const _ []) cEl c0) (m 2) cF2 c0
  have cNP : CompF (fun _ => True) newP :=
    cf_sel _ (fun z => selE (fS 1 z) (fS 3 z) (eqV z).length 0) (fS 3) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fS 1) (fS 3) (fun z => (eqV z).length) (fun _ => 0) (m 1) (m 3) cEl c0) (m 3) cF2 c0
  have cNB : CompF (fun _ => True) newB :=
    cf_sel _ (fun z => selE (tk 1 z) (fS 4 z) (eqV z).length 0) (fS 4) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fun z => tk 1 z) (fS 4) (fun z => (eqV z).length) (fun _ => 0) cT (m 4) cEl c0) (m 4) cF2 c0
  have cND : CompF (fun _ => True) (newD dd) :=
    cf_sel _ (fS 5) (fun z => tk 1 z) (fun z => (eqD dd z).length) (fun _ => 0) (m 5) cT (cf_lenOf _ _ cD) c0
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  exact cf_cons2 _ _ _ (m 0) (cf_cons2 _ _ _ (Found.Pnp3127.cf_c (fS 1) nxR (m 1) cf_nxR)
    (cf_cons2 _ _ _ cNF (cf_cons2 _ _ _ cNP (cf_cons2 _ _ _ cNB (cf_cons2 _ _ _ cND (cf_cons2 _ _ _ (m 6) cN))))))

end Found.Sl3557

#print axioms Found.Sl3557.fS_stF
#print axioms Found.Sl3557.beq_owf
#print axioms Found.Sl3557.beq1
#print axioms Found.Sl3557.len_trb
#print axioms Found.Sl3557.hFs_val
#print axioms Found.Sl3557.cf_hFs
