/-
  ns/TruncError.lean — T37 cycle 1039 (goal G683, piece a): the truncation error of the Galerkin force. For a mode list
  lM, a sub-truncation given by a Boolean predicate inN (lN = lM.filter inN) and fields u, v:
    restr_eq   Nl over lN of (u, v) = Nl over lM of (u|_N, v|_N)
    trunc_err  Nl_lM(a, a) − Nl_lN(a, a) = Nl_lM(a|_H, a) + Nl_lM(a|_N, a|_H)      (H = complement of N)
  So the restriction of a solution of the lM-scheme to the modes of lN solves the lN-scheme up to the error
  E = N(a_H, a) + N(a_N, a_H), whose energy ForceTwoScale / ForceUniform bound by the high-mode part a_H.

  Lean 4 core plus ns/ForceDiff (sub3, a_split), ns/ForceBilin (Nl_add_left/right, v3_ext), ns/ForceLip (Nl_congr).
-/
import ns.ForceDiff

namespace TruncError
open DetChain NSChain LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBilin ForceTwoScale EnstDiff ForceDiff

section Gen
variable {R : Type} (K : CRing R) {I : Type}

def restr (inN : I → Bool) (u : I → V3 R) (p : I) : V3 R := cond (inN p) (u p) (z3 K)
def hiF (inN : I → Bool) (u : I → V3 R) (p : I) : V3 R := cond (inN p) (z3 K) (u p)

theorem u_split (inN : I → Bool) (u : I → V3 R) (p : I) : u p = addF K (restr K inN u) (hiF K inN u) p := by
  show u p = add3 K (cond (inN p) (u p) (z3 K)) (cond (inN p) (z3 K) (u p))
  cases inN p with
  | true =>
    apply v3_ext
    · show (u p).x = K.add (u p).x K.zero; lib_ring
    · show (u p).y = K.add (u p).y K.zero; lib_ring
    · show (u p).z = K.add (u p).z K.zero; lib_ring
  | false =>
    apply v3_ext
    · show (u p).x = K.add K.zero (u p).x; lib_ring
    · show (u p).y = K.add K.zero (u p).y; lib_ring
    · show (u p).z = K.add K.zero (u p).z; lib_ring

/-- a sum over l of terms vanishing off the predicate equals the sum over the filtered list -/
theorem lsum_filter (inN : I → Bool) (f : I → R) (hf : ∀ p, inN p = false → f p = K.zero) :
    ∀ (l : List I), lsum K f l = lsum K f (l.filter inN)
  | [] => rfl
  | p :: l => by
    have ih := lsum_filter inN f hf l
    show K.add (f p) (lsum K f l) = lsum K f (List.filter inN (p :: l))
    rw [show List.filter inN (p :: l) = cond (inN p) (p :: List.filter inN l) (List.filter inN l) by
      show (match inN p with | true => p :: List.filter inN l | false => List.filter inN l) = _
      cases inN p <;> rfl]
    cases hp : inN p with
    | true => show K.add (f p) (lsum K f l) = K.add (f p) (lsum K f (List.filter inN l)); rw [ih]
    | false => show K.add (f p) (lsum K f l) = lsum K f (List.filter inN l); rw [hf p hp, ih]; lib_ring

theorem lsum_ext_on {f g : I → R} : ∀ (l : List I), (∀ i, i ∈ l → f i = g i) → lsum K f l = lsum K g l
  | [], _ => rfl
  | p :: l, h => by
    show K.add (f p) (lsum K f l) = K.add (g p) (lsum K g l)
    rw [h p (List.Mem.head _), lsum_ext_on l (fun i hi => h i (List.Mem.tail _ hi))]

theorem mem_filter_true (inN : I → Bool) (x : I) : ∀ (l : List I), x ∈ l.filter inN → inN x = true
  | [], h => nomatch h
  | p :: l, h => by
    have h' : x ∈ cond (inN p) (p :: List.filter inN l) (List.filter inN l) := by
      have e : List.filter inN (p :: l) = cond (inN p) (p :: List.filter inN l) (List.filter inN l) := by
        show (match inN p with | true => p :: List.filter inN l | false => List.filter inN l) = _
        cases inN p <;> rfl
      rw [← e]; exact h
    cases hp : inN p with
    | true =>
      rw [hp] at h'
      cases h' with
      | head => exact hp
      | tail _ h'' => exact mem_filter_true inN x l h''
    | false => rw [hp] at h'; exact mem_filter_true inN x l h'

/-- one component: Σ_p Σ_q coef(u) v_q over the filtered list = the same over lM for the restricted fields -/
theorem comp_restr (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (sel : V3 R → R) (hsel : sel (z3 K) = K.zero) :
    lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (sel (v q))) (l.filter inN)) (l.filter inN)
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (restr K inN u) p q r) (sel (restr K inN v q))) l) l := by
  -- inner sums
  have inner : ∀ p, lsum K (fun q => K.mul (coef K δ ι k (restr K inN u) p q r) (sel (restr K inN v q))) l
      = lsum K (fun q => K.mul (coef K δ ι k (restr K inN u) p q r) (sel (v q))) (l.filter inN) := by
    intro p
    rw [lsum_filter K inN _ (fun q hq => by
      show K.mul _ (sel (cond (inN q) (v q) (z3 K))) = K.zero
      rw [hq]; show K.mul _ (sel (z3 K)) = K.zero; rw [hsel]; lib_ring) l]
    exact lsum_ext_on K _ (fun q hq => by
      show K.mul _ (sel (cond (inN q) (v q) (z3 K))) = _
      rw [mem_filter_true inN q l hq]; rfl)
  rw [lsum_ext K _ _ inner l]
  rw [lsum_filter K inN _ (fun p hp => by
    have hc : ∀ q, coef K δ ι k (restr K inN u) p q r = K.zero := by
      intro q
      show K.mul (δ p q r) (K.mul ι (dot3 K (cond (inN p) (u p) (z3 K)) (k q))) = K.zero
      rw [hp]; show K.mul (δ p q r) (K.mul ι (K.add (K.add (K.mul K.zero (k q).x) (K.mul K.zero (k q).y)) (K.mul K.zero (k q).z))) = K.zero
      lib_ring
    rw [lsum_ext K _ (fun _ => K.zero) (fun q => by rw [hc q]; lib_ring)]
    exact lsum_zero K _) l]
  symm
  exact lsum_ext_on K _ (fun p hp => lsum_ext_on K _ (fun q _ => by
    have hpN := mem_filter_true inN p l hp
    show K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (cond (inN p) (u p) (z3 K)) (k q)))) (sel (v q))
      = K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (sel (v q))
    rw [hpN]; rfl))

theorem restr_eq (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I) :
    Nl K (l.filter inN) δ ι k u v r = Nl K l δ ι k (restr K inN u) (restr K inN v) r := by
  apply v3_ext
  · exact comp_restr K l inN δ ι k u v r (fun w => w.x) rfl
  · exact comp_restr K l inN δ ι k u v r (fun w => w.y) rfl
  · exact comp_restr K l inN δ ι k u v r (fun w => w.z) rfl

theorem trunc_err (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι : R) (k a : I → V3 R) (r : I) :
    sub3 K (Nl K l δ ι k a a r) (Nl K (l.filter inN) δ ι k a a r)
      = add3 K (Nl K l δ ι k (hiF K inN a) a r) (Nl K l δ ι k (restr K inN a) (hiF K inN a) r) := by
  rw [restr_eq K l inN δ ι k a a r]
  rw [ForceLip.Nl_congr K l δ ι k a (addF K (restr K inN a) (hiF K inN a)) a (addF K (restr K inN a) (hiF K inN a)) r
    (u_split K inN a) (u_split K inN a), Nl_diff]
  rw [ForceLip.Nl_congr K l δ ι k (hiF K inN a) (hiF K inN a) (addF K (restr K inN a) (hiF K inN a)) a r (fun _ => rfl)
    (fun p => (u_split K inN a p).symm)]
  generalize Nl K l δ ι k (restr K inN a) (restr K inN a) r = A
  generalize Nl K l δ ι k (hiF K inN a) a r = B
  generalize Nl K l δ ι k (restr K inN a) (hiF K inN a) r = C
  apply v3_ext
  · show K.add (K.add (K.add A.x B.x) C.x) (K.neg A.x) = K.add B.x C.x; lib_ring
  · show K.add (K.add (K.add A.y B.y) C.y) (K.neg A.y) = K.add B.y C.y; lib_ring
  · show K.add (K.add (K.add A.z B.z) C.z) (K.neg A.z) = K.add B.z C.z; lib_ring

end Gen

end TruncError

#print axioms TruncError.u_split
#print axioms TruncError.lsum_filter
#print axioms TruncError.comp_restr
#print axioms TruncError.restr_eq
#print axioms TruncError.trunc_err
