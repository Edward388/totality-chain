/-
  lib/EZAWCob.lean — T46 shared library: (EZ ∘ AW)^* is a cochain map (agent1 SC S4e, Künneth).
  With σ a simplex of X × Y with m + 2 vertices, A = p1 σ, B = p2 σ,
      ezawP m θ σ = Σ_((p,q), p+q=m) EZ^*θ (front_p A, back_p B),
      ezawP (m+1) (δθ) σ = Σ_(i<m+2) (−1)^i ezawP m θ (d_i σ).
  Proof: EZ^* commutes with δ (lib/EZCob) on each decomposition, then the Alexander–Whitney identity (lib/AWCob).
    pairs_last          the last decomposition split off
    front_form, back_form   front and back faces of the right length are of the form x :: a
    tz_split            δ⊗ = (a-faces) + (−1)^P (b-faces)
    ezaw_cob
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZCob
import lib.AWCob

namespace LibEZAWCob
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibShufPath LibAWEZ LibShufSign LibEZCobAux LibEZCob LibAWCob

theorem front_form : ∀ (P Q : Nat) (l : List Nat), l.length = P + Q + 1 → ∃ x a, l.take (P + 1) = x :: a ∧ a.length = P
  | _, _, [], h => nomatch h
  | 0, _, x :: _, _ => ⟨x, [], rfl, rfl⟩
  | P + 1, Q, x :: t, h => by
    have ht : t.length = P + Q + 1 := by
      have h' : t.length + 1 = (P + Q + 1) + 1 := h.trans (congrArg Nat.succ (succ_add' P Q))
      exact Nat.succ.inj h'
    obtain ⟨x', a', h1, h2⟩ := front_form P Q t ht
    exact ⟨x, x' :: a', by show x :: t.take (P + 1) = _; rw [h1], congrArg Nat.succ h2⟩

theorem back_form : ∀ (P Q : Nat) (l : List Nat), l.length = P + Q + 1 → ∃ y b, l.drop P = y :: b ∧ b.length = Q
  | _, _, [], h => nomatch h
  | 0, Q, y :: b, h => ⟨y, b, rfl, Nat.succ.inj (h.trans (congrArg Nat.succ (Nat.zero_add Q)))⟩
  | P + 1, Q, _ :: t, h => by
    have ht : t.length = P + Q + 1 := by
      have h' : t.length + 1 = (P + Q + 1) + 1 := h.trans (congrArg Nat.succ (succ_add' P Q))
      exact Nat.succ.inj h'
    exact back_form P Q t ht

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)

theorem pairs_last (f : Nat × Nat → R) : ∀ m, sum (toSemi K) f (pairs (m + 1))
    = K.add (sum (toSemi K) (fun e => f (e.1, e.2 + 1)) (pairs m)) (f (m + 1, 0))
  | 0 => by
    show K.add (f (0, 1)) (K.add (f (1, 0)) K.zero) = K.add (K.add (f (0, 1)) K.zero) (f (1, 0))
    lib_ring
  | m + 1 => by
    have ih : sum (toSemi K) (fun e => f (e.1 + 1, e.2)) (pairs (m + 1))
        = K.add (sum (toSemi K) (fun e => f (e.1 + 1, e.2 + 1)) (pairs m)) (f (m + 1 + 1, 0)) :=
      pairs_last (fun e => f (e.1 + 1, e.2)) m
    have e1 : sum (toSemi K) f ((pairs (m + 1)).map (fun e => (e.1 + 1, e.2)))
        = sum (toSemi K) (fun e => f (e.1 + 1, e.2)) (pairs (m + 1)) := sum_map (toSemi K) _ _ _
    have e2 : sum (toSemi K) (fun e => f (e.1, e.2 + 1)) ((pairs m).map (fun e => (e.1 + 1, e.2)))
        = sum (toSemi K) (fun e => f (e.1 + 1, e.2 + 1)) (pairs m) := sum_map (toSemi K) _ _ _
    show K.add (f (0, m + 1 + 1)) (sum (toSemi K) f ((pairs (m + 1)).map (fun e => (e.1 + 1, e.2))))
      = K.add (K.add (f (0, m + 1 + 1)) (sum (toSemi K) (fun e => f (e.1, e.2 + 1)) ((pairs m).map (fun e => (e.1 + 1, e.2)))))
          (f (m + 1 + 1, 0))
    rw [e1, e2, ih]
    lib_ring

/-- the a-faces of δ⊗ at bidegree (P, Q). -/
def Ap : Nat → Nat → (List Nat → R) → List Nat → List Nat → R
  | 0, _, _, _, _ => K.zero
  | p + 1, q, θ, a, b => TA K pr p q θ a b

/-- (−1)^P times the b-faces of δ⊗ at bidegree (P, Q). -/
def Bp : Nat → Nat → (List Nat → R) → List Nat → List Nat → R
  | _, 0, _, _, _ => K.zero
  | p, q + 1, θ, a, b => K.mul (sg K p) (TB K pr p q θ a b)

theorem tz_split : ∀ (P Q : Nat) (θ : List Nat → R) (a b : List Nat),
    tz K pr P Q θ a b = K.add (Ap K pr P Q θ a b) (Bp K pr P Q θ a b)
  | 0, 0, _, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | 0, q + 1, θ, a, b => by
    show TB K pr 0 q θ a b = K.add K.zero (K.mul K.one (TB K pr 0 q θ a b)); lib_ring
  | p + 1, 0, θ, a, b => by
    show TA K pr p 0 θ a b = K.add (TA K pr p 0 θ a b) K.zero; lib_ring
  | _ + 1, _ + 1, _, _, _ => rfl

/-- (EZ ∘ AW)^* on a simplex with m + 1 vertices, decompositions listed by pairs m. -/
def ezawP (m : Nat) (θ : List Nat → R) (σ : List Nat) : R :=
  sum (toSemi K) (fun e => ezp K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs m)

theorem len_map' (f : Nat → Nat) : ∀ l : List Nat, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

/-- **(EZ ∘ AW)^* is a cochain map.** -/
theorem ezaw_cob (m : Nat) (θ : List Nat → R) (σ : List Nat) (hσ : σ.length = m + 2) :
    ezawP K pr p1 p2 (m + 1) (cob K (m + 1) θ) σ
      = sum (toSemi K) (fun i => K.mul (sg K i) (ezawP K pr p1 p2 m θ (del σ i))) (rng (m + 2)) := by
  -- each decomposition: EZ^* δ = δ⊗ EZ^*
  have step1 : ezawP K pr p1 p2 (m + 1) (cob K (m + 1) θ) σ
      = sum (toSemi K) (fun e => tz K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1)) :=
    sum_pairs_ext K _ _ (m + 1) (fun P Q hPQ => by
      show ezp K pr P Q (cob K (m + 1) θ) ((σ.map p1).take (P + 1)) ((σ.map p2).drop P)
        = tz K pr P Q θ ((σ.map p1).take (P + 1)) ((σ.map p2).drop P)
      have hl1 : (σ.map p1).length = P + Q + 1 := (len_map' p1 σ).trans (hσ.trans (congrArg Nat.succ hPQ.symm))
      have hl2 : (σ.map p2).length = P + Q + 1 := (len_map' p2 σ).trans (hσ.trans (congrArg Nat.succ hPQ.symm))
      obtain ⟨x, a, hfa, hla⟩ := front_form P Q (σ.map p1) hl1
      obtain ⟨y, b, hfb, hlb⟩ := back_form P Q (σ.map p2) hl2
      rw [hfa, hfb, ← hPQ]
      have h1 : 1 ≤ P + Q := by rw [hPQ]; exact Nat.succ_le_succ (Nat.zero_le m)
      exact ez_cob K pr P Q h1 θ x a y b hla hlb)
  rw [step1]
  -- split δ⊗ into a-faces and b-faces and regroup by decompositions of m
  have step2 : sum (toSemi K) (fun e => tz K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))
      = K.add (sum (toSemi K) (fun e => Ap K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1)))
          (sum (toSemi K) (fun e => Bp K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))) := by
    refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
    exact sum_ext (toSemi K) _ _ (fun (e : Nat × Nat) => tz_split K pr e.1 e.2 θ _ _) _
  have stepA : sum (toSemi K) (fun e => Ap K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))
      = sum (toSemi K) (fun e => apart K (fun p q a b => ezp K pr p q θ a b) e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m) := by
    show K.add K.zero (sum (toSemi K) _ ((pairs m).map (fun e => (e.1 + 1, e.2)))) = _
    rw [sum_map]
    show K.add K.zero (sum (toSemi K) (fun e => apart K (fun p q a b => ezp K pr p q θ a b) e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m)) = _
    lib_ring
  have stepB : sum (toSemi K) (fun e => Bp K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))
      = sum (toSemi K) (fun e => bpart K (fun p q a b => ezp K pr p q θ a b) e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m) := by
    rw [pairs_last K (fun e => Bp K pr e.1 e.2 θ ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) m]
    show K.add (sum (toSemi K) (fun e => bpart K (fun p q a b => ezp K pr p q θ a b) e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m))
      K.zero = _
    lib_ring
  rw [step2, stepA, stepB]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  refine Eq.trans (aw_cob K (fun p q a b => ezp K pr p q θ a b) m (σ.map p1) (σ.map p2)) ?_
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (sum (toSemi K) (fun e => ezp K pr e.1 e.2 θ ((del (σ.map p1) i).take (e.1 + 1))
        ((del (σ.map p2) i).drop e.1)) (pairs m))
      = K.mul (sg K i) (sum (toSemi K) (fun e => ezp K pr e.1 e.2 θ (((del σ i).map p1).take (e.1 + 1))
        (((del σ i).map p2).drop e.1)) (pairs m))
    rw [del_map p1 σ i, del_map p2 σ i]) _

end LibEZAWCob

#print axioms LibEZAWCob.front_form
#print axioms LibEZAWCob.back_form
#print axioms LibEZAWCob.pairs_last
#print axioms LibEZAWCob.tz_split
#print axioms LibEZAWCob.ezaw_cob
