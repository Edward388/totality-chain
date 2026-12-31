/-
  T330 generated piece Sl3562 (gen_seedless.py from found/Pnp3562, seedless count of Pnp3613/Pnp3614). found/Sl3562 -- H67 route (i), step 8f-5b-4j: the prep call from the round state to the scan state.
  The round state stT c by y (cSP n L l hh P) it t of Pnp3436 carries the query head
  aH = enc (tr (n + 1)) (enc (tr L) (enc (tr |P|) (pchain P))) as the fourth field of its cSP field (aOf_val). The prep
  map hPf runs the prefix search srchF of Pnp3561 on enc aH (enc (tr L) []) and writes the starting state of the
  table scan: the search result u, the current point y of the round state, not found, and the query field
  qF n L |P| (pchain P) of Pnp3559 (hPf_val). For P = pairsOf f ps the head is hQ n L f ps, so u is the search result
  srch (Pq n L f ps) L [] of the gap argument (hPf_gap). Under NP_RM in P_RM (a theorem hypothesis, never an axiom)
  hPf is computed on round states (cf_hPf).
    * aOf, aOf_val, InR, qOf, qOf_val, hPf, hPf_val, hPf_gap, cf_hPf.
  CIC dependence: none.
-/
import found.Sl3561
import found.Sl3436
import found.Pnp3614
namespace Found.Sl3562
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Sl3385 (fS cf_fS)
open Found.Sl3436 (stT fS_stT)
open Found.Pnp3379 (cSP)
open Found.Sl3557 (stF)
open Found.Sl3558 (encSt)
open Found.Sl3559 (qF)
open Found.Sl3560 (sS hQ)
open Found.Sl3561 (srchF InS srchF_val cf_srchF)

/-- the query head inside the round state. -/
def aOf (z : List Bool) : List Bool := fldT 3 (fS 3 z)

/-- the head as a field of the round state. -/
def aH (n L : Nat) (P : List (Prod (List Bool) Bool)) : List Bool :=
  enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (Found.Pnp2629.pchain P)))

theorem aOf_val (b : Bool) (c : Nat) (by_ y it t : List Bool) (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) :
    aOf (b :: stT c by_ y (cSP n L l hh P) it t) = aH n L P := by
  unfold aOf
  rw [(fS_stT b c by_ y (cSP n L l hh P) it t).2.2.2.1]
  unfold cSP Found.Pnp3377.cS
  rw [fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  rfl

/-- the query field built from the head. -/
def qOf (a : List Bool) : List Bool := enc (fldT 0 a) (enc (fldT 1 a) (enc (fldT 2 a) (enc (sET (sET (sET a))) [])))

theorem qOf_val (n L : Nat) (P : List (Prod (List Bool) Bool)) :
    qOf (aH n L P) = qF n L P.length (Found.Pnp2629.pchain P) := by
  unfold qOf aH qF
  rw [fldT_enc0, fldT_encS, fldT_enc0, fldT_encS, fldT_encS, fldT_enc0, sET_enc, sET_enc, sET_enc]

/-- the search input. -/
def sIn (z : List Bool) : List Bool := enc (aOf z) (enc (fldT 1 (aOf z)) [])

/-- **the prep map.** -/
def hPf (z : List Bool) : List Bool := stF (fET (srchF (sIn z))) (fS 2 z) [] [] [false] [false] (qOf (aOf z))

/-- the round states. -/
def InR (z : List Bool) : Prop :=
  Exists fun b : Bool => Exists fun c : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool =>
  Exists fun it : List Bool => Exists fun t : List Bool => Exists fun n : Nat => Exists fun L : Nat =>
  Exists fun l : Nat => Exists fun hh : Nat => Exists fun P : List (Prod (List Bool) Bool) =>
    z = b :: stT c by_ y (cSP n L l hh P) it t

theorem sIn_val (b : Bool) (c : Nat) (by_ y it t : List Bool) (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) :
    sIn (b :: stT c by_ y (cSP n L l hh P) it t) = enc (aH n L P) (enc (tr L) []) := by
  unfold sIn
  rw [aOf_val]
  unfold aH
  rw [fldT_encS, fldT_enc0]

/-- **its value on a round state.** -/
theorem hPf_val (b : Bool) (c : Nat) (by_ y it t : List Bool) (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) :
    hPf (b :: stT c by_ y (cSP n L l hh P) it t) =
      stF (fET (srchF (enc (aH n L P) (enc (tr L) [])))) y [] [] [false] [false] (qF n L P.length (Found.Pnp2629.pchain P)) := by
  unfold hPf
  rw [sIn_val, aOf_val, qOf_val, (fS_stT b c by_ y (cSP n L l hh P) it t).2.2.1]

/-- **on the pairs of the gap argument it starts the scan with the search result.** -/
theorem hPf_gap (b : Bool) (c : Nat) (by_ y it t : List Bool) (n L l hh : Nat) (f : List Bool -> Bool)
    (ps : List (List Bool)) :
    hPf (b :: stT c by_ y (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) it t) =
      encSt (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])
        (qF n L (Found.Pnp2673.pairsOf f ps).length (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ps)))
        ((false, [], false, false), y) := by
  rw [hPf_val]
  have e : aH n L (Found.Pnp2673.pairsOf f ps) = hQ n L f ps := rfl
  rw [e, srchF_val]
  unfold sS
  rw [fET_enc]
  rfl

theorem cf_aOf : CompF Found.Pnp267.T aOf := Found.Pnp3127.cf_c (fS 3) (fldT 3) (cf_fS 3) (cf_fldT 3)

theorem cf_sIn : CompF Found.Pnp267.T sIn :=
  cf_cons2 _ _ _ cf_aOf (cf_cons2 _ _ _ (Found.Pnp3127.cf_c aOf (fldT 1) cf_aOf (cf_fldT 1)) (Found.Owf222.cf_nil _))

theorem cf_qOf : CompF Found.Pnp267.T qOf :=
  cf_cons2 _ _ _ (cf_fldT 0) (cf_cons2 _ _ _ (cf_fldT 1) (cf_cons2 _ _ _ (cf_fldT 2)
    (cf_cons2 _ _ _ (Found.Pnp3127.cf_c (fun z => sET (sET z)) sET (Found.Pnp3127.cf_c sET sET cf_sET cf_sET) cf_sET)
      (Found.Owf222.cf_nil _))))

/-- **under NP_RM in P_RM the prep map is computed on round states.** -/
theorem cf_hPf (hp : Found.Pnp3035.NPinP) : CompF InR hPf := by
  have cS : CompF InR (fun z => srchF (sIn z)) :=
    cf_comp InR InS sIn srchF (cf_mono _ _ _ cf_sIn (fun _ _ => True.intro)) (cf_srchF hp) (fun z hz => by
      have ⟨b, c, by_, y, it, t, n, L, l, hh, P, e⟩ := hz
      rw [e, sIn_val]
      exact ⟨aH n L P, L, rfl⟩)
  have m := fun (h : List Bool -> List Bool) (ch : CompF Found.Pnp267.T h) => (cf_mono Found.Pnp267.T InR h ch (fun _ _ => True.intro) : CompF InR h)
  have cN := Found.Owf222.cf_nil InR
  have cF : CompF InR (fun _ => [false]) := Found.Pnp271.cf_const _ [false]
  exact cf_cons2 _ _ _ (cf_comp InR Found.Pnp267.T _ fET cS cf_fET (fun _ _ => True.intro))
    (cf_cons2 _ _ _ (m _ (cf_fS 2)) (cf_cons2 _ _ _ cN (cf_cons2 _ _ _ cN (cf_cons2 _ _ _ cF (cf_cons2 _ _ _ cF
      (cf_cons2 _ _ _ (m _ (Found.Pnp3127.cf_c aOf qOf cf_aOf cf_qOf)) cN))))))

end Found.Sl3562

#print axioms Found.Sl3562.aOf_val
#print axioms Found.Sl3562.qOf_val
#print axioms Found.Sl3562.sIn_val
#print axioms Found.Sl3562.hPf_val
#print axioms Found.Sl3562.hPf_gap
#print axioms Found.Sl3562.cf_aOf
#print axioms Found.Sl3562.cf_sIn
#print axioms Found.Sl3562.cf_qOf
#print axioms Found.Sl3562.cf_hPf
