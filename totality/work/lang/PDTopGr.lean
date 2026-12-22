/-
  lang/PDTopGr — SC_MAP step S4d, the top class of (Δ, ∂Δ) in the ungraded and the graded relative model.
  In lang/PDRel.rel the boundary chain G may be any chain on X, and cob (m+1) on a word τ with m + 1 letters also
  reads del τ (m+1) = τ (del_len_self: deleting past the end changes nothing). So cob (m+1) ψ τ = cob m ψ τ + s ψ(τ)
  with s = sg (m+1), s s = 1 (cob_top), and evaluation at τ is the boundary of the chain s·ev_τ modulo the shorter
  words (top_bd_degen): in the ungraded model the top relative class vanishes. In the graded model (ZG, BdG: chains
  of degree m only see words with m + 1 letters, onLen) evaluation at τ is still a relative cycle (top_cycG), but
  if X has no word with m + 2 letters it is not a boundary unless 1 = 0 (top_not_bdG, tested on the indicator
  cochain of τ, built from the Boolean word equality weq). So the duality ladder must use the graded model.
    del_len_self, beq_self, weq, weq_self, and_false', weq_false, onLen, cob_top, top_bd_degen, ZG, BdG, top_cycG,
    top_not_bdG
  Lean 4 core plus lang/PDTopCyc, lang/PDSign; proofs by hand (lib_ring), no axioms.
-/
import lang.PDTopCyc
import lang.PDSign
import lib.RingTac

namespace PDTopGr

open DetChain LibRing LibSum SimpCob MVGlue PDLoc PDRel PDTopCyc

/-- deleting the vertex just past the end changes nothing. -/
theorem del_len_self : ∀ (σ : List Nat) (m : Nat), σ.length = m → del σ m = σ
  | [], _, _ => rfl
  | _ :: _, 0, h => Nat.noConfusion h
  | x :: l, m + 1, h => congrArg (List.cons x) (del_len_self l m (congrArg Nat.pred h))

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- Boolean equality of words. -/
def weq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.beq a b && weq s t

theorem weq_self : ∀ σ : List Nat, weq σ σ = true
  | [] => rfl
  | a :: s => by
    show (Nat.beq a a && weq s s) = true
    rw [beq_self a, weq_self s]
    rfl

theorem and_false' : ∀ b : Bool, (b && false) = false
  | true => rfl
  | false => rfl

/-- a shorter word is a different word. -/
theorem weq_false : ∀ σ τ : List Nat, Nat.blt σ.length τ.length = true → weq σ τ = false
  | [], [], h => by cases h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: s, b :: t, h => by
    show (Nat.beq a b && weq s t) = false
    have h' : Nat.blt s.length t.length = true := h
    rw [weq_false s t h']
    exact and_false' _

/-- the words of X with exactly n letters. -/
def onLen (X : List Nat → Bool) (n : Nat) : List Nat → Bool := fun σ => X σ && Nat.beq σ.length n

section
variable {R : Type} (K : CRing R)

/-- **on a word with m + 1 letters, cob (m+1) is cob m plus the degenerate term sg (m+1) ψ(τ).** -/
theorem cob_top (τ : List Nat) (m : Nat) (hl : τ.length = m + 1) (ψ : List Nat → R) :
    cob K (m + 1) ψ τ = K.add (cob K m ψ τ) (K.mul (sg K (m + 1)) (ψ τ)) := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del τ i))) (rng (m + 1 + 1)) = _
  rw [sum_rng_succ (toSemi K) _ (m + 1)]
  show K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del τ i))) (rng (m + 1)))
    (K.mul (sg K (m + 1)) (ψ (del τ (m + 1)))) = _
  rw [del_len_self τ (m + 1) hl]
  rfl

/-- **in the ungraded model the top relative cycle is a boundary.** -/
theorem top_bd_degen (X : List Nat → Bool) (cX : Closed X) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hl : τ.length = m + 1) : (rel K X (short X (m + 1)) m).Bd (evW τ) := by
  have hc := (top_cycle K X cX τ m hτ hl).2
  refine ⟨⟨ev_lin K τ, ev_loc (R := R) X τ hτ⟩, fun ψ => K.mul (sg K (m + 1)) (ψ τ),
    ⟨⟨fun a b => ?_, fun c a => ?_⟩, fun ψ ψ' h => ?_⟩, ?_⟩
  · show K.mul (sg K (m + 1)) (K.add (a τ) (b τ)) = K.add (K.mul (sg K (m + 1)) (a τ)) (K.mul (sg K (m + 1)) (b τ))
    lib_ring
  · show K.mul (sg K (m + 1)) (K.mul c (a τ)) = K.mul c (K.mul (sg K (m + 1)) (a τ))
    lib_ring
  · show K.mul (sg K (m + 1)) (ψ τ) = K.mul (sg K (m + 1)) (ψ' τ)
    rw [h τ hτ]
  · have q := PDSign.sg_sq' K (m + 1)
    have hs : Loc (short X (m + 1)) (fun ψ => K.neg (K.mul (sg K (m + 1)) (evW τ (cob K m ψ)))) :=
      fun ψ ψ' h => by
        show K.neg (K.mul (sg K (m + 1)) (evW τ (cob K m ψ))) = K.neg (K.mul (sg K (m + 1)) (evW τ (cob K m ψ')))
        exact congrArg (fun z => K.neg (K.mul (sg K (m + 1)) z)) (hc ψ ψ' h)
    refine loc_ext (short X (m + 1)) _ _ (fun ψ => ?_) hs
    show K.neg (K.mul (sg K (m + 1)) (cob K m ψ τ))
      = K.add (ψ τ) (K.neg (K.mul (sg K (m + 1)) (cob K (m + 1) ψ τ)))
    rw [cob_top K τ m hl ψ]
    have e : K.add (ψ τ) (K.neg (K.mul (sg K (m + 1)) (K.add (cob K m ψ τ) (K.mul (sg K (m + 1)) (ψ τ)))))
        = K.add (K.mul (K.add K.one (K.neg (K.mul (sg K (m + 1)) (sg K (m + 1))))) (ψ τ))
          (K.neg (K.mul (sg K (m + 1)) (cob K m ψ τ))) := by lib_ring
    rw [e, q]
    lib_ring

/-- graded relative cycles: chains of degree m see only words with m + 1 letters. -/
def ZG (X Y : List Nat → Bool) (m : Nat) (F : (List Nat → R) → R) : Prop :=
  (Lin K F ∧ Loc (onLen X (m + 1)) F) ∧ Loc Y (fun θ => F (cob K m θ))

/-- graded relative boundaries: the chain G of degree m + 1 sees only words with m + 2 letters. -/
def BdG (X Y : List Nat → Bool) (m : Nat) (F : (List Nat → R) → R) : Prop :=
  (Lin K F ∧ Loc (onLen X (m + 1)) F) ∧ Exists fun G : (List Nat → R) → R =>
    (Lin K G ∧ Loc (onLen X (m + 2)) G) ∧ Loc Y (fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1) ψ))))

/-- **evaluation at a word with m + 1 letters is a graded relative cycle.** -/
theorem top_cycG (X : List Nat → Bool) (cX : Closed X) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hl : τ.length = m + 1) : ZG K X (short X (m + 1)) m (evW τ) :=
  ⟨⟨ev_lin K τ, ev_loc (R := R) (onLen X (m + 1)) τ (PDBall.and_t _ _ hτ (by
    show Nat.beq τ.length (m + 1) = true
    rw [hl]
    exact beq_self (m + 1)))⟩, (top_cycle K X cX τ m hτ hl).2⟩

/-- **if X has no word with m + 2 letters, the graded top cycle is not a boundary (unless 1 = 0).** -/
theorem top_not_bdG (X : List Nat → Bool) (τ : List Nat) (m : Nat) (hl : τ.length = m + 1)
    (hX : ∀ σ, X σ = true → Nat.beq σ.length (m + 2) = false)
    (h : BdG K X (short X (m + 1)) m (evW τ)) : K.one = K.zero := by
  obtain ⟨_, G, ⟨_, hG⟩, hY⟩ := h
  have hc : ∀ ψ ψ' : List Nat → R, G ψ = G ψ' := fun ψ ψ' => hG ψ ψ' (fun σ hσ => by
    have e := (hX σ (PDBall.and_l' _ _ hσ)).symm.trans (PDBall.and_r' _ _ hσ)
    cases e)
  have ag : ∀ σ, short X (m + 1) σ = true → cond (weq σ τ) K.one K.zero = K.zero := fun σ hσ => by
    have hb : Nat.blt σ.length τ.length = true := by
      rw [hl]
      exact PDBall.and_r' _ _ hσ
    rw [weq_false σ τ hb]
    rfl
  have e := hY (fun σ => cond (weq σ τ) K.one K.zero) (fun _ => K.zero) ag
  have e2 : K.add K.one (K.neg (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero))))
      = K.add K.zero (K.neg (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero)))) := by
    have e1 : evW τ (fun σ => cond (weq σ τ) K.one K.zero) = K.one := by
      show cond (weq τ τ) K.one K.zero = K.one
      rw [weq_self τ]
      rfl
    have l : K.add (evW τ (fun σ => cond (weq σ τ) K.one K.zero))
        (K.neg (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero))))
        = K.add K.zero (K.neg (G (cob K (m + 1) (fun _ => K.zero)))) := e
    rw [e1, hc (cob K (m + 1) (fun _ => K.zero)) (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero))] at l
    exact l
  calc K.one = K.add (K.add K.one (K.neg (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero)))))
        (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero))) := by lib_ring
    _ = K.add (K.add K.zero (K.neg (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero)))))
        (G (cob K (m + 1) (fun σ => cond (weq σ τ) K.one K.zero))) := by rw [e2]
    _ = K.zero := by lib_ring

end

end PDTopGr

#print axioms PDTopGr.del_len_self
#print axioms PDTopGr.beq_self
#print axioms PDTopGr.weq
#print axioms PDTopGr.weq_self
#print axioms PDTopGr.and_false'
#print axioms PDTopGr.weq_false
#print axioms PDTopGr.onLen
#print axioms PDTopGr.cob_top
#print axioms PDTopGr.top_bd_degen
#print axioms PDTopGr.ZG
#print axioms PDTopGr.BdG
#print axioms PDTopGr.top_cycG
#print axioms PDTopGr.top_not_bdG
