/-
  T330 piece 2449. found/Pnp2449 -- tools for the Sigma_3 collapse (M8, collapse step 2).

  acc_prefixE: the pointwise, choice-free form of Pnp2448.acc_prefix: if L is in InAccD and for every length m some
  string p of length at most pe q m has T x = L (p ++ x) for all x of length m, then T is in InAccD (the prefix is
  taken inside the proof for each length, so no function m |-> p is needed).
  srch V k x := some w of length k x makes V (enc x w) true (anyB over allBits). np_exact: if V is polynomial-time
  (BF) and accepts only witnesses of length k x <= |x|, then srch V k is in NP_RM.
  tagU L1 L2 L3 reads two tag bits; acc_tag: if tagU L1 L2 L3 is in InAccD, so is each L_i.
    * acc_prefixE, srch, srch_iff, np_exact, tagU, acc_tag1, acc_tag2, acc_tag3.
  CIC dependence: none.
-/
import found.Pnp2448
import found.Pnp1062
import lib.acc.AccRestrict

namespace Found.Pnp2449

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp815 (AF evA)
open Found.Pnp821 (encA)
open Found.Pnp191 (asg)
open Found.Pnp2329 (InAccD)
open Found.Pnp2448 (sgP oa_sgP len_sub dp_sgP mod_sgP ev_sgP)
open LibAccCompose (substA)
open LibAccRestrict (anyB allBits anyB_all)

theorem acc_prefixE (L T : List Bool -> Bool) (q : PE)
    (hT : forall m, Exists fun p : List Bool => p.length <= pe q m /\ forall x : List Bool, x.length = m -> T x = L (p ++ x))
    (h : InAccD L) : InAccD T := by
  have ⟨e, d, M, hf⟩ := h
  refine ⟨.add (comp e (.add q .x)) (comp e (.add q .x)), d + 1, M, fun n => ?_⟩
  have ⟨p, hpq, hpT⟩ := hT n
  have ⟨f, hl, hd, hm, hv⟩ := hf (p.length + n)
  refine ⟨substA (sgP p) f, ?_, ?_, ?_, ?_⟩
  · have hs := len_sub (sgP p) (fun i => oa_sgP p i) f
    have hp : pe e (p.length + n) <= pe (comp e (.add q .x)) n := by
      rw [pe_comp]
      exact pe_mono _ _ (Nat.add_le_add_right hpq n) e
    have hb := Nat.le_trans hl hp
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) hs) (Nat.add_le_add hb hb)
  · exact Nat.le_trans (LibAccCompose.dp_sub _ 1 (dp_sgP p) f) (Nat.add_le_add_right hd 1)
  · exact Found.Pnp2298.modLe_of M _ (LibAccCompose.mod_sub _ M (mod_sgP M p) f (Found.Pnp2298.modLe_to M f hm))
  · intro x hx
    rw [LibAccCompose.ev_sub]
    have hc : evA (fun i => evA (asg x) (sgP p i)) f = evA (asg (p ++ x)) f :=
      LibAccCompose.ev_congr _ _ (fun i => ev_sgP x p i) f
    rw [hc, hv (p ++ x) (by rw [Found.Pnp2398.len_appG, hx]), hpT x hx]

/-- Some witness of length k x is accepted by V. -/
def srch (V : List Bool -> Bool) (k : List Bool -> Nat) (x : List Bool) : Bool :=
  anyB (fun w => V (enc x w)) (allBits (k x))

theorem srch_iff (V : List Bool -> Bool) (k : List Bool -> Nat) (x : List Bool) :
    srch V k x = true <-> Exists fun w : List Bool => w.length = k x /\ V (enc x w) = true :=
  anyB_all (fun w => V (enc x w)) (k x)

theorem np_exact (V : List Bool -> Bool) (k : List Bool -> Nat) (hV : Found.Pnp1010.BF Found.Pnp267.T V)
    (hk : forall x w, V (enc x w) = true -> w.length = k x /\ w.length <= x.length) :
    Found.Owf4.InNPrm (srch V k) := by
  refine ⟨V, .x, Found.Pnp1062.inP_bf V hV, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have ⟨w, _, hw⟩ := (srch_iff V k x).1 h
    exact ⟨w, (hk x w hw).2, hw⟩
  · have ⟨w, _, hw⟩ := h
    exact (srch_iff V k x).2 ⟨w, (hk x w hw).1, hw⟩

/-- Tagged union: two leading tag bits choose the language. -/
def tagU (L1 L2 L3 : List Bool -> Bool) : List Bool -> Bool
  | [] => false
  | [_] => false
  | false :: false :: r => L1 r
  | false :: true :: r => L2 r
  | true :: false :: r => L3 r
  | true :: true :: r => L3 r

theorem acc_tag1 (L1 L2 L3 : List Bool -> Bool) (h : InAccD (tagU L1 L2 L3)) : InAccD L1 :=
  acc_prefixE (tagU L1 L2 L3) L1 (.c 2) (fun _ => ⟨[false, false], Nat.le_refl 2, fun _ _ => rfl⟩) h

theorem acc_tag2 (L1 L2 L3 : List Bool -> Bool) (h : InAccD (tagU L1 L2 L3)) : InAccD L2 :=
  acc_prefixE (tagU L1 L2 L3) L2 (.c 2) (fun _ => ⟨[false, true], Nat.le_refl 2, fun _ _ => rfl⟩) h

theorem acc_tag3 (L1 L2 L3 : List Bool -> Bool) (h : InAccD (tagU L1 L2 L3)) : InAccD L3 :=
  acc_prefixE (tagU L1 L2 L3) L3 (.c 2) (fun _ => ⟨[true, false], Nat.le_refl 2, fun _ _ => rfl⟩) h

end Found.Pnp2449

#print axioms Found.Pnp2449.acc_prefixE
#print axioms Found.Pnp2449.srch_iff
#print axioms Found.Pnp2449.np_exact
#print axioms Found.Pnp2449.acc_tag1
#print axioms Found.Pnp2449.acc_tag2
#print axioms Found.Pnp2449.acc_tag3
