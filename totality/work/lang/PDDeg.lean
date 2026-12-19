/-
  lang/PDDeg — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): splitting the functionals of
  lang/PDRel by degree. The functionals on cochains of lang/PDRel carry no degree. On a complex X whose words all
  have fewer than N letters (for instance the boundary ∂Δ of a simplex), a linear functional F local to X is the sum
  of its degree parts
      F ψ = Σ_(k<N) F (cut k ψ),   cut k ψ = ψ on words of length k, 0 elsewhere                 (deg_split)
  and on words of length m + 1 the coboundary cob m only reads the cochain in degree m:
      cob m θ σ = cob m (cut m θ) σ   for |σ| = m + 1                                              (cob_cut)
  (deleting a letter of such a word leaves m letters, del_len). These are the first steps towards the top degree
  of the base case (Δ, ∂Δ), where the cycles of the functional model are compared with the chains of
  lang/SphereHLow degree by degree.
    beq_self, beq_ne, cut, cut_eq, cut_ne, del_len, cob_cut, cutSum, cutSum_high, cutSum_low, Fsum, F_zero,
    F_cutSum, deg_split
  Lean 4 core plus lang/PDRel; proofs by hand (lib_ring), no axioms.
-/
import lang.PDRel
import lib.RingTac

namespace PDDeg

open DetChain LibRing SimpCob PDLoc PDRel

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_ne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beq_ne a b (fun e => h (congrArg (· + 1) e))

/-- deleting a letter of a word of length m + 1 leaves m letters. -/
theorem del_len : ∀ (σ : List Nat) (i m : Nat), σ.length = m + 1 → i < m + 1 → (del σ i).length = m
  | [], _, _, h, _ => Nat.noConfusion h
  | _ :: _, 0, _, h, _ => congrArg Nat.pred h
  | _ :: _, i + 1, 0, _, hi => absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
  | _ :: l, i + 1, m + 1, h, hi =>
    congrArg (· + 1) (del_len l i m (congrArg Nat.pred h) (Nat.lt_of_succ_lt_succ hi))

section
variable {R : Type} (K : CRing R)

/-- the degree-k part of a cochain: ψ on words of length k, 0 elsewhere. -/
def cut (k : Nat) (ψ : List Nat → R) : List Nat → R := fun σ => cond (Nat.beq σ.length k) (ψ σ) K.zero

theorem cut_eq (k : Nat) (ψ : List Nat → R) (σ : List Nat) (h : σ.length = k) : cut K k ψ σ = ψ σ := by
  show cond (Nat.beq σ.length k) (ψ σ) K.zero = ψ σ
  rw [h, beq_self k]
  rfl

theorem cut_ne (k : Nat) (ψ : List Nat → R) (σ : List Nat) (h : σ.length ≠ k) : cut K k ψ σ = K.zero := by
  show cond (Nat.beq σ.length k) (ψ σ) K.zero = K.zero
  rw [beq_ne σ.length k h]
  rfl

/-- **on words of length m + 1, cob m reads only the degree-m part.** -/
theorem cob_cut (m : Nat) (θ : List Nat → R) (σ : List Nat) (hσ : σ.length = m + 1) :
    cob K m θ σ = cob K m (cut K m θ) σ :=
  sum_ext_lt K _ _ (m + 1) (fun i hi => by
    show K.mul (sg K i) (θ (del σ i)) = K.mul (sg K i) (cut K m θ (del σ i))
    rw [cut_eq K m θ (del σ i) (del_len σ i m hσ hi)])

/-- the sum of the degree parts below N. -/
def cutSum (ψ : List Nat → R) : Nat → List Nat → R
  | 0 => fun _ => K.zero
  | N + 1 => fun σ => K.add (cutSum ψ N σ) (cut K N ψ σ)

theorem cutSum_high (ψ : List Nat → R) (σ : List Nat) : ∀ N : Nat, N ≤ σ.length → cutSum K ψ N σ = K.zero
  | 0, _ => rfl
  | N + 1, h => by
    show K.add (cutSum K ψ N σ) (cut K N ψ σ) = K.zero
    rw [cutSum_high ψ σ N (Nat.le_of_succ_le h), cut_ne K N ψ σ (fun e => Nat.ne_of_lt h e.symm)]
    exact K.zero_add K.zero

theorem cutSum_low (ψ : List Nat → R) (σ : List Nat) : ∀ N : Nat, σ.length < N → cutSum K ψ N σ = ψ σ
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show K.add (cutSum K ψ N σ) (cut K N ψ σ) = ψ σ
    cases Nat.lt_or_ge σ.length N with
    | inl hl =>
      rw [cutSum_low ψ σ N hl, cut_ne K N ψ σ (Nat.ne_of_lt hl)]
      lib_ring
    | inr hg =>
      have he : σ.length = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [cutSum_high K ψ σ N hg, cut_eq K N ψ σ he]
      exact K.zero_add _

/-- Σ_(k<N) F (cut k ψ). -/
def Fsum (F : (List Nat → R) → R) (ψ : List Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (Fsum F ψ N) (F (cut K N ψ))

/-- a linear functional local to some X vanishes on the zero cochain. -/
theorem F_zero (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) :
    F (fun _ => K.zero) = K.zero := by
  have e : F (fun _ => K.zero) = F (fun _ => K.mul K.zero K.zero) :=
    hX _ _ (fun _ _ => by
      show K.zero = K.mul K.zero K.zero
      lib_ring)
  rw [e, hF.2 K.zero (fun _ => K.zero)]
  lib_ring

theorem F_cutSum (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F)
    (ψ : List Nat → R) : ∀ N : Nat, F (cutSum K ψ N) = Fsum K F ψ N
  | 0 => F_zero K X F hF hX
  | N + 1 => by
    show F (fun σ => K.add (cutSum K ψ N σ) (cut K N ψ σ)) = K.add (Fsum K F ψ N) (F (cut K N ψ))
    rw [hF.1 (cutSum K ψ N) (cut K N ψ), F_cutSum X F hF hX ψ N]

/-- **a local linear functional on a complex of words with fewer than N letters is the sum of its degree
  parts.** -/
theorem deg_split (X : List Nat → Bool) (N : Nat) (hN : ∀ σ, X σ = true → σ.length < N)
    (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) (ψ : List Nat → R) :
    F ψ = Fsum K F ψ N :=
  (hX ψ (cutSum K ψ N) (fun σ hσ => (cutSum_low K ψ σ N (hN σ hσ)).symm)).trans (F_cutSum K X F hF hX ψ N)

end

end PDDeg

#print axioms PDDeg.beq_self
#print axioms PDDeg.beq_ne
#print axioms PDDeg.del_len
#print axioms PDDeg.cut
#print axioms PDDeg.cut_eq
#print axioms PDDeg.cut_ne
#print axioms PDDeg.cob_cut
#print axioms PDDeg.cutSum
#print axioms PDDeg.cutSum_high
#print axioms PDDeg.cutSum_low
#print axioms PDDeg.Fsum
#print axioms PDDeg.F_zero
#print axioms PDDeg.F_cutSum
#print axioms PDDeg.deg_split
