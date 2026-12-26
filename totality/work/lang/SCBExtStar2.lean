/-
  lang/SCBExtStar2 — SC_MAP step S11-B6 (Lieberman route, continued): the involution σ of lang/SCBExtStar is a
  Hodge-star type operator on Λ^*(Q^(2g)):
      L = σ Λ σ                                (star_conj', starN_conj2: the other half of Λ = σ L σ)
      wd(σ s) + wd(s) = 2g                     (wd_sig, wt_star: σ maps weight w to weight 2g − w)
  so σ exchanges L and Λ and reverses the grading: σ H σ = −H, an algebraic model of the Weyl element of SL_2.
    wsd, wd_sig, star_conj', starN_conj2, wt_star
  Lean 4 core plus lang/SCBExtStar and lang/SCBExtHL; proofs by hand (lib_nat), no axioms.
-/
import lang.SCBExtStar
import lang.SCBExtHL

namespace SCBExtStar2

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBExtStar

theorem wsd : ∀ d, d < 4 → wdig (sd d) + wdig d = 2
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => (lt4_absurd n h).elim

/-- **σ maps weight w to weight 2g − w.** -/
theorem wd_sig : ∀ g s, Valid g s → wd g (sig s) + wd g s = g + g
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have h' : d < 4 ∧ Valid g t := h
    show wdig (sd d) + wd g (sig t) + (wdig d + wd g t) = g + 1 + (g + 1)
    have e1 : wdig (sd d) + wd g (sig t) + (wdig d + wd g t) = (wdig (sd d) + wdig d) + (wd g (sig t) + wd g t) := by
      lib_nat
    rw [e1, wsd d h'.1, wd_sig g t h'.2]
    lib_nat

section
variable {R : Type} (K : CRing R)

/-- **L = σ Λ σ on digit lists.** -/
theorem star_conj' (g : Nat) (f : List Nat → R) (s : List Nat) :
    Lg K g f s = Λg K g (fun u => f (sig u)) (sig s) := by
  have h := star_conj K g (fun u => f (sig u)) (sig s)
  rw [sig_sig s] at h
  rw [← h]
  exact Lg_ext K g f (fun u => f (sig (sig u))) (fun u => by rw [sig_sig u]) s

/-- **L = σ Λ σ on Nat-indexed vectors.** -/
theorem starN_conj2 (g : Nat) (v : Nat → R) (i : Nat) : starN g (ΛN K g (starN g v)) i = LN K g v i := by
  have hv := sig_valid g (dec g i) (dec_valid g i)
  have e1 : starN g (ΛN K g (starN g v)) i = Λg K g (fun s => starN g v (enc s (tl g i))) (sig (dec g i)) :=
    ΛN_enc K g (starN g v) (sig (dec g i)) (tl g i) hv
  have e2 : Λg K g (fun s => starN g v (enc s (tl g i))) (sig (dec g i))
      = Λg K g (fun u => (fun s => v (enc s (tl g i))) (sig u)) (sig (dec g i)) :=
    Λg_extV K g _ _ (fun u hu => starN_enc g v u (tl g i) hu) (sig (dec g i)) hv
  rw [e1, e2]
  exact (star_conj' K g (fun s => v (enc s (tl g i))) (dec g i)).symm

end

/-- **on Nat indices: the weight of σ(i) is 2g minus the weight of i.** -/
theorem wt_star (g i : Nat) : wtN g (enc (sig (dec g i)) (tl g i)) + wtN g i = g + g := by
  have hv := sig_valid g (dec g i) (dec_valid g i)
  have h := dec_enc g (sig (dec g i)) (tl g i) hv
  show wd g (dec g (enc (sig (dec g i)) (tl g i))) + wd g (dec g i) = g + g
  rw [h.1]
  exact wd_sig g (dec g i) (dec_valid g i)

end SCBExtStar2

#print axioms SCBExtStar2.wsd
#print axioms SCBExtStar2.wd_sig
#print axioms SCBExtStar2.star_conj'
#print axioms SCBExtStar2.starN_conj2
#print axioms SCBExtStar2.wt_star
