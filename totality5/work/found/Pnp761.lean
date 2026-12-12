/-
  T330 piece 761. found/Pnp761 -- the second level of the register-machine hierarchy and its
  collapse when NP_RM is inside P_RM (route (a)-2, step (viii): the alternating classes PPST
  needs; route (a)-3: the collapse used with Kannan-type and Karp--Lipton-type arguments).

  P_RM is closed under complement (p_compl: the output of a decider, Pnp262.outF, followed by the
  head negation Pnp270.negb) and under pointwise equality of languages (inP_congr; no function
  extensionality). InSig2 L: L x holds iff some y (|y| <= B |x|) makes every z (|z| <= B' |enc x y|)
  accepted by a P_RM predicate on enc (enc x y) z. If NP_RM is inside P_RM, the inner universal part
  is the complement of an NP_RM language (bounded search Pnp76.upTo), so it is in P_RM, and then
  the outer existential part is an NP_RM language, so it is in P_RM too (sig2_collapse).
    * negb_out, inP_congr, p_compl, InSig2, inner_iff, bool_eq_of_iff, sig2_collapse.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp262
import found.Pnp270
import found.Pnp76

namespace Found.Pnp761

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM InPrm InNPrm outBit)
open Found.Owf185 (Comp comp_comp)
open Found.Owf219 (cf_id)
open Found.Pnp260 (comp_of_cfT)
open Found.Pnp262 (outF res_dec comp_outF inP_of_comp)
open Found.Pnp270 (negb cf_negb)
open Found.Pnp241 (sel_le sel_gt)
open Found.Pnp76 (upTo upTo_true upTo_of)

theorem negb_out : forall u : List Bool, outBit (negb u) = !(outBit u)
  | [] => congrArg outBit (sel_gt [false] (Found.Pnp23.tr 1) 1 0 (Nat.lt_succ_self 0))
  | false :: _ => congrArg outBit (sel_gt [false] (Found.Pnp23.tr 1) 1 0 (Nat.lt_succ_self 0))
  | true :: l => congrArg outBit (sel_le [false] (Found.Pnp23.tr 1) 1 (Found.Owf308.lead l + 1)
      (Nat.succ_le_succ (Nat.zero_le _)))

theorem inP_congr (L L' : List Bool -> Bool) (h : InPrm L) (he : forall x, L x = L' x) : InPrm L' :=
  match h with
  | ⟨D, e, hD⟩ => ⟨D, e, fun x => match hD x with
    | ⟨N, y, h1, h2, h3, h4⟩ => ⟨N, y, h1, h2, h3, h4.trans (he x)⟩⟩

theorem p_compl (L : List Bool -> Bool) (h : InPrm L) : InPrm (fun x => !(L x)) := by
  have ⟨D, e, hD⟩ := h
  have hc : Comp (fun z => negb (outF D e z)) :=
    comp_comp (outF D e) negb (comp_outF D e L hD) (comp_of_cfT negb (cf_negb _ (fun z => z) (cf_id _)))
  refine inP_congr _ _ (inP_of_comp _ hc) (fun x => ?_)
  show outBit (negb (outF D e x)) = !(L x)
  rw [negb_out, (res_dec D e L hD x).2]

/-- The second level: an existential and a universal bounded quantifier over a P_RM predicate. -/
def InSig2 (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun b : PE => Exists fun b' : PE => InPrm V /\
    forall x, L x = true <-> Exists fun y : List Bool => y.length <= pe b x.length /\
      forall z : List Bool, z.length <= pe b' (enc x y).length -> V (enc (enc x y) z) = true

/-- The universal part as a Boolean: the complement of a bounded search. -/
theorem inner_iff (V : List Bool -> Bool) (b' : PE) (u : List Bool) :
    (!(upTo (fun z => !(V (enc u z))) (pe b' u.length))) = true <->
      forall z : List Bool, z.length <= pe b' u.length -> V (enc u z) = true := by
  refine Iff.intro (fun h z hz => ?_) (fun h => ?_)
  · cases e : V (enc u z) with
    | true => rfl
    | false =>
      have hu : upTo (fun z => !(V (enc u z))) (pe b' u.length) = true :=
        upTo_of _ z (by show (!(V (enc u z))) = true; rw [e]; rfl) _ hz
      rw [hu] at h
      exact Bool.noConfusion h
  · cases e : upTo (fun z => !(V (enc u z))) (pe b' u.length) with
    | false => rfl
    | true =>
      have ⟨z, hz, hv⟩ := upTo_true _ _ e
      have hv' : V (enc u z) = true := h z hz
      have hv'' : (!(V (enc u z))) = true := hv
      rw [hv'] at hv''
      exact Bool.noConfusion hv''

theorem bool_eq_of_iff (a c : Bool) (h : a = true <-> c = true) : a = c := by
  cases a with
  | true => exact (h.1 rfl).symm
  | false =>
    cases c with
    | true => exact h.2 rfl
    | false => rfl

/-- If NP_RM is inside P_RM, so is the second level. -/
theorem sig2_collapse (h : forall L, InNPrm L -> InPrm L) (L : List Bool -> Bool) (hs : InSig2 L) : InPrm L := by
  have ⟨V, b, b', hV, hL⟩ := hs
  have hLc : InNPrm (fun u => upTo (fun z => !(V (enc u z))) (pe b' u.length)) :=
    ⟨fun w => !(V w), b', p_compl V hV, fun u => Iff.intro
      (fun hu => upTo_true _ _ hu)
      (fun hz => match hz with
        | ⟨z, hz1, hz2⟩ => upTo_of _ z hz2 _ hz1)⟩
  have hin := p_compl _ (h _ hLc)
  have hL2 : InNPrm (fun x => upTo (fun y => !(upTo (fun z => !(V (enc (enc x y) z))) (pe b' (enc x y).length)))
      (pe b x.length)) :=
    ⟨fun w => !(upTo (fun z => !(V (enc w z))) (pe b' w.length)), b, hin, fun x => Iff.intro
      (fun hu => upTo_true _ _ hu)
      (fun hz => match hz with
        | ⟨y, hy1, hy2⟩ => upTo_of _ y hy2 _ hy1)⟩
  refine inP_congr _ _ (h _ hL2) (fun x => bool_eq_of_iff _ _ (Iff.intro (fun hu => ?_) (fun hx => ?_)))
  · have ⟨y, hy, hv⟩ := upTo_true _ _ hu
    exact (hL x).2 ⟨y, hy, (inner_iff V b' (enc x y)).1 hv⟩
  · have ⟨y, hy, hz⟩ := (hL x).1 hx
    exact upTo_of _ y ((inner_iff V b' (enc x y)).2 hz) _ hy

end Found.Pnp761

#print axioms Found.Pnp761.negb_out
#print axioms Found.Pnp761.inP_congr
#print axioms Found.Pnp761.p_compl
#print axioms Found.Pnp761.inner_iff
#print axioms Found.Pnp761.bool_eq_of_iff
#print axioms Found.Pnp761.sig2_collapse
