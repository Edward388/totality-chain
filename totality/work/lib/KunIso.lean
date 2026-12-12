/-
  lib/KunIso.lean — T46 shared library: chain-level Künneth on cohomology (agent1 SC S4e).
  Tensor coboundary of a family β p q a b of total degree m, at bidegree (P, Q) (P + Q = m + 1):
      Aq β P Q a b = Σ_i (−1)^i β (P−1) Q (d_i a) b           (0 when P = 0)
      Bq β P Q a b = (−1)^P Σ_j (−1)^j β P (Q−1) a (d_j b)     (0 when Q = 0)
    take_map, drop_map
    aw_tz        AW^*(δ⊗ β) = δ (AW^* β)
    kun_inj      injectivity: if EZ^*θ = δ⊗β for a cocycle θ, then θ = δ(AW^*β − Hs θ)
    kun_surj     surjectivity: for a tensor cocycle G normalized in both arguments, AW^*G is a cocycle with EZ^*(AW^*G) = G
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZAWGen
import lib.EZAWClass

namespace LibKunIso
open DetChain LibRing LibSum SimpCup SimpCob LibNormCochain LibShufPath LibAWEZ LibShufSign LibAWCob LibEZAWCob
  LibAcycHtpy LibEZAWHtpy LibEZAWClass LibEZAWGen LibSimpCochainMap

theorem take_map (f : Nat → Nat) : ∀ (k : Nat) (l : List Nat), (l.map f).take k = (l.take k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: l => congrArg (List.cons (f x)) (take_map f k l)

theorem drop_map (f : Nat → Nat) : ∀ (k : Nat) (l : List Nat), (l.map f).drop k = (l.drop k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: l => drop_map f k l

variable {R : Type} (K : CRing R)

/-- the a-faces of the tensor coboundary. -/
def Aq (β : Nat → Nat → List Nat → List Nat → R) : Nat → Nat → List Nat → List Nat → R
  | 0, _, _, _ => K.zero
  | p + 1, q, A, B => sum (toSemi K) (fun i => K.mul (sg K i) (β p q (del A i) B)) (rng (p + 2))

/-- (−1)^P times the b-faces of the tensor coboundary. -/
def Bq (β : Nat → Nat → List Nat → List Nat → R) : Nat → Nat → List Nat → List Nat → R
  | _, 0, _, _ => K.zero
  | p, q + 1, A, B => K.mul (sg K p) (sum (toSemi K) (fun j => K.mul (sg K j) (β p q A (del B j))) (rng (q + 2)))

variable (p1 p2 : Nat → Nat)

/-- **AW^* commutes with the coboundaries.** -/
theorem aw_tz (β : Nat → Nat → List Nat → List Nat → R) (m : Nat) (σ : List Nat) :
    sum (toSemi K) (fun e => K.add (Aq K β e.1 e.2 ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1))
        (Bq K β e.1 e.2 ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1))) (pairs (m + 1))
      = cob K (m + 1) (awG K p1 p2 m β) σ := by
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  have stepA : sum (toSemi K) (fun e => Aq K β e.1 e.2 ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))
      = sum (toSemi K) (fun e => apart K β e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m) := by
    show K.add K.zero (sum (toSemi K) _ ((pairs m).map (fun e => (e.1 + 1, e.2)))) = _
    rw [sum_map]
    show K.add K.zero (sum (toSemi K) (fun e => apart K β e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m)) = _
    lib_ring
  have stepB : sum (toSemi K) (fun e => Bq K β e.1 e.2 ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) (pairs (m + 1))
      = sum (toSemi K) (fun e => bpart K β e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m) := by
    rw [pairs_last K (fun e => Bq K β e.1 e.2 ((σ.map p1).take (e.1 + 1)) ((σ.map p2).drop e.1)) m]
    show K.add (sum (toSemi K) (fun e => bpart K β e.1 e.2 (σ.map p1) (σ.map p2)) (pairs m)) K.zero = _
    lib_ring
  rw [stepA, stepB]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  refine Eq.trans (aw_cob K β m (σ.map p1) (σ.map p2)) ?_
  exact sum_ext (toSemi K) _ _ (fun i => congrArg (K.mul (sg K i)) (sum_ext (toSemi K) _ _ (fun (e : Nat × Nat) => by
    show β e.1 e.2 ((del (σ.map p1) i).take (e.1 + 1)) ((del (σ.map p2) i).drop e.1)
      = β e.1 e.2 (((del σ i).take (e.1 + 1)).map p1) (((del σ i).drop e.1).map p2)
    rw [del_map p1 σ i, del_map p2 σ i, take_map, drop_map]) _)) _

variable (pr : Nat → Nat → Nat)

/-- **injectivity**: a cocycle whose Eilenberg–Zilber image is a tensor coboundary is a coboundary. -/
theorem kun_inj (hpr : ∀ v, pr (p1 v) (p2 v) = v) (vtx : List Nat → Nat) (m : Nat) (θ : List Nat → R)
    (hθ : ∀ τ, cob K (m + 2) θ τ = K.zero) (β : Nat → Nat → List Nat → List Nat → R)
    (hβ : ∀ (P Q : Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat), P + Q = m + 1 → a.length = P → b.length = Q →
      ezp K pr P Q θ (x :: a) (y :: b) = K.add (Aq K β P Q (x :: a) (y :: b)) (Bq K β P Q (x :: a) (y :: b)))
    (σ : List Nat) (hσ : σ.length = m + 2) :
    θ σ = cob K (m + 1) (fun τ => sub K (awG K p1 p2 m β τ) (Hs K (ezawP K pr p1 p2) vtx m θ τ)) σ := by
  have hc := ezaw_class K pr p1 p2 vtx hpr (m + 1) θ hθ σ hσ
  have hz : ezawP K pr p1 p2 (m + 1) θ σ = cob K (m + 1) (awG K p1 p2 m β) σ := by
    refine Eq.trans ?_ (aw_tz K p1 p2 β m σ)
    exact sum_pairs_ext K _ _ (m + 1) (fun P Q hPQ => by
      show ezp K pr P Q θ ((σ.map p1).take (P + 1)) ((σ.map p2).drop P) = _
      have hl1 : (σ.map p1).length = P + Q + 1 := (len_map' p1 σ).trans (hσ.trans (congrArg Nat.succ hPQ.symm))
      have hl2 : (σ.map p2).length = P + Q + 1 := (len_map' p2 σ).trans (hσ.trans (congrArg Nat.succ hPQ.symm))
      obtain ⟨x, a, hfa, hla⟩ := front_form P Q (σ.map p1) hl1
      obtain ⟨y, b, hfb, hlb⟩ := back_form P Q (σ.map p2) hl2
      show _ = K.add (Aq K β P Q ((σ.map p1).take (P + 1)) ((σ.map p2).drop P))
        (Bq K β P Q ((σ.map p1).take (P + 1)) ((σ.map p2).drop P))
      rw [hfa, hfb]
      exact hβ P Q x a y b hPQ hla hlb)
  have hL : Lo K (ezawP K pr p1 p2) vtx (m + 1) θ σ = cob K (m + 1) (Hs K (ezawP K pr p1 p2) vtx m θ) σ := rfl
  have hs : cob K (m + 1) (fun τ => sub K (awG K p1 p2 m β τ) (Hs K (ezawP K pr p1 p2) vtx m θ τ)) σ
      = sub K (cob K (m + 1) (awG K p1 p2 m β) σ) (cob K (m + 1) (Hs K (ezawP K pr p1 p2) vtx m θ) σ) :=
    sum_sub_lin K _ _ _
  rw [hs, ← hz, ← hL, ← hc]
  show θ σ = K.add (ezawP K pr p1 p2 (m + 1) θ σ) (K.neg (K.add (ezawP K pr p1 p2 (m + 1) θ σ) (K.neg (θ σ))))
  lib_ring

/-- **surjectivity**: a tensor cocycle normalized in both arguments is the Eilenberg–Zilber image of the cocycle AW^*G. -/
theorem kun_surj (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y) (m : Nat)
    (G : Nat → Nat → List Nat → List Nat → R)
    (hG1 : ∀ p q a b, Deg a → G p q a b = K.zero) (hG2 : ∀ p q a b, Deg b → G p q a b = K.zero)
    (hG : ∀ P Q A B, K.add (Aq K G P Q A B) (Bq K G P Q A B) = K.zero) :
    (∀ σ, cob K (m + 1) (awG K p1 p2 m G) σ = K.zero) ∧
    (∀ (P Q x : Nat) (a : List Nat) (y : Nat) (b : List Nat), P + Q = m → a.length = P → b.length = Q →
      ezp K pr P Q (awG K p1 p2 m G) (x :: a) (y :: b) = G P Q (x :: a) (y :: b)) := by
  refine ⟨fun σ => ?_, fun P Q x a y b hPQ ha hb => ?_⟩
  · rw [← aw_tz K p1 p2 G m σ]
    exact (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e => hG _ _ _ _) _).trans (sum_zero (toSemi K) _)
  · subst hPQ
    exact ez_awG K pr p1 p2 hp1 hp2 G hG1 hG2 P Q x a y b ha hb

end LibKunIso

#print axioms LibKunIso.take_map
#print axioms LibKunIso.drop_map
#print axioms LibKunIso.aw_tz
#print axioms LibKunIso.kun_inj
#print axioms LibKunIso.kun_surj
