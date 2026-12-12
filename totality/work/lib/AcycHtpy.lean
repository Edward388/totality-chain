/-
  lib/AcycHtpy.lean — T46 shared library: the cone construction of a chain homotopy (acyclic models in cochain form;
  agent1 SC S4e, Künneth: EZ ∘ AW ≃ id). Let Ts n be an operator on cochains (the dual of a chain map T on n-simplices)
  that is linear, equal to the identity on vertices, and commutes with δ. For a choice of vertex vtx σ put
      Hs 0 θ σ = 0,   Hs (n+1) θ σ = Ts (n+1) θ_v σ − θ_v σ − Σ_(i<n+2) (−1)^i Hs n θ_v (d_i σ),   θ_v = θ(v :: ·), v = vtx σ
  (dually H σ = v * (Tσ − σ − H∂σ)). Then for every n-simplex σ
      Ts n θ σ − θ σ = Hs n (δθ) σ + (δ Hs (n−1) θ) σ        (Lo: no second term when n = 0).
    len_del           a face has one vertex less
    hs_sub, hs_ext    Hs is linear
    htpy              the homotopy identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeVertex
import lib.SimpCobCob

namespace LibAcycHtpy
open DetChain LibRing LibSum SimpCup SimpCob LibConeVertex LibSimpCobCob

theorem len_del : ∀ (σ : List Nat) (i : Nat), i < σ.length → (del σ i).length + 1 = σ.length
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => congrArg Nat.succ (len_del l i (Nat.le_of_succ_le_succ h))

variable {R : Type} (K : CRing R) (Ts : Nat → (List Nat → R) → List Nat → R) (vtx : List Nat → Nat)

/-- the cochain form of the cone homotopy. -/
def Hs : Nat → (List Nat → R) → List Nat → R
  | 0, _, _ => K.zero
  | n + 1, θ, σ =>
    sub K (sub K (Ts (n + 1) (hc (vtx σ) θ) σ) (hc (vtx σ) θ σ))
      (sum (toSemi K) (fun i => K.mul (sg K i) (Hs n (hc (vtx σ) θ) (del σ i))) (rng (n + 2)))

/-- the lower term: δ(Hs (n−1) θ), and 0 in degree 0. -/
def Lo : Nat → (List Nat → R) → List Nat → R
  | 0, _, _ => K.zero
  | m + 1, θ, σ => cob K (m + 1) (Hs K Ts vtx m θ) σ

variable (hext : ∀ n (f g : List Nat → R), (∀ τ, f τ = g τ) → ∀ σ, Ts n f σ = Ts n g σ)
  (hsub : ∀ n (f g : List Nat → R) σ, Ts n (fun τ => sub K (f τ) (g τ)) σ = sub K (Ts n f σ) (Ts n g σ))

theorem sum_sub_lin (f g : Nat → R) (l : List Nat) :
    sum (toSemi K) (fun i => K.mul (sg K i) (sub K (f i) (g i))) l
      = sub K (sum (toSemi K) (fun i => K.mul (sg K i) (f i)) l) (sum (toSemi K) (fun i => K.mul (sg K i) (g i)) l) := by
  rw [← sum_sub]
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (K.add (f i) (K.neg (g i))) = K.add (K.mul (sg K i) (f i)) (K.neg (K.mul (sg K i) (g i))); lib_ring) l

include hext in
theorem hs_ext : ∀ n (f g : List Nat → R), (∀ τ, f τ = g τ) → ∀ σ, Hs K Ts vtx n f σ = Hs K Ts vtx n g σ
  | 0, _, _, _, _ => rfl
  | n + 1, f, g, h, σ => by
    show sub K (sub K (Ts (n + 1) (hc (vtx σ) f) σ) (hc (vtx σ) f σ))
        (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) f) (del σ i))) (rng (n + 2)))
      = sub K (sub K (Ts (n + 1) (hc (vtx σ) g) σ) (hc (vtx σ) g σ))
        (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i))) (rng (n + 2)))
    have hv : ∀ τ, hc (vtx σ) f τ = hc (vtx σ) g τ := fun τ => h _
    rw [hext (n + 1) _ _ hv σ, hv σ]
    rw [sum_ext (toSemi K) _ (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i)))
      (fun i => by rw [hs_ext n _ _ hv (del σ i)])]

include hsub in
theorem hs_sub : ∀ n (f g : List Nat → R) σ,
    Hs K Ts vtx n (fun τ => sub K (f τ) (g τ)) σ = sub K (Hs K Ts vtx n f σ) (Hs K Ts vtx n g σ)
  | 0, _, _, _ => by show K.zero = K.add K.zero (K.neg K.zero); lib_ring
  | n + 1, f, g, σ => by
    show sub K (sub K (Ts (n + 1) (hc (vtx σ) (fun τ => sub K (f τ) (g τ))) σ) (sub K (f (vtx σ :: σ)) (g (vtx σ :: σ))))
        (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) (fun τ => sub K (f τ) (g τ))) (del σ i))) (rng (n + 2)))
      = sub K (sub K (sub K (Ts (n + 1) (hc (vtx σ) f) σ) (f (vtx σ :: σ)))
          (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) f) (del σ i))) (rng (n + 2))))
        (sub K (sub K (Ts (n + 1) (hc (vtx σ) g) σ) (g (vtx σ :: σ)))
          (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i))) (rng (n + 2))))
    have e1 : Ts (n + 1) (hc (vtx σ) (fun τ => sub K (f τ) (g τ))) σ
        = sub K (Ts (n + 1) (hc (vtx σ) f) σ) (Ts (n + 1) (hc (vtx σ) g) σ) :=
      hsub (n + 1) (hc (vtx σ) f) (hc (vtx σ) g) σ
    have e2 : sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) (fun τ => sub K (f τ) (g τ))) (del σ i))) (rng (n + 2))
        = sub K (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) f) (del σ i))) (rng (n + 2)))
            (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) g) (del σ i))) (rng (n + 2))) := by
      rw [← sum_sub_lin K]
      exact sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K i) (Hs K Ts vtx n (fun τ => sub K (f (vtx σ :: τ)) (g (vtx σ :: τ))) (del σ i)) = _
        exact congrArg (K.mul (sg K i)) (hs_sub n (hc (vtx σ) f) (hc (vtx σ) g) (del σ i))) _
    rw [e1, e2]
    show K.add (K.add (K.add _ (K.neg _)) (K.neg (K.add _ (K.neg _)))) (K.neg (K.add _ (K.neg _)))
      = K.add (K.add (K.add _ (K.neg _)) (K.neg _)) (K.neg (K.add (K.add _ (K.neg _)) (K.neg _)))
    lib_ring

variable (h0 : ∀ (θ : List Nat → R) (σ : List Nat), σ.length = 1 → Ts 0 θ σ = θ σ)
  (hcob : ∀ n (θ : List Nat → R) (σ : List Nat), σ.length = n + 2 →
    Ts (n + 1) (cob K (n + 1) θ) σ = sum (toSemi K) (fun i => K.mul (sg K i) (Ts n θ (del σ i))) (rng (n + 2)))

theorem sum_lo_zero : ∀ (n : Nat) (θ : List Nat → R) (σ : List Nat),
    sum (toSemi K) (fun i => K.mul (sg K i) (Lo K Ts vtx n θ (del σ i))) (rng (n + 2)) = K.zero
  | 0, θ, σ => by
    show sum (toSemi K) (fun i => K.mul (sg K i) K.zero) (rng 2) = K.zero
    show K.add (K.mul _ K.zero) (K.add (K.mul _ K.zero) K.zero) = K.zero
    lib_ring
  | m + 1, θ, σ => cob_cob K (m + 1) (Hs K Ts vtx m θ) σ

include hext hsub h0 hcob in
/-- **the homotopy identity** Ts n θ σ − θ σ = Hs n (δθ) σ + Lo n θ σ on n-simplices. -/
theorem htpy : ∀ (n : Nat) (θ : List Nat → R) (σ : List Nat), σ.length = n + 1 →
    sub K (Ts n θ σ) (θ σ) = K.add (Hs K Ts vtx n (cob K (n + 1) θ) σ) (Lo K Ts vtx n θ σ)
  | 0, θ, σ, h => by
    rw [h0 θ σ h]
    show K.add (θ σ) (K.neg (θ σ)) = K.add K.zero K.zero
    lib_ring
  | n + 1, θ, σ, h => by
    -- abbreviations
    have hv : ∀ τ, hc (vtx σ) (cob K (n + 1 + 1) θ) τ = sub K (θ τ) (cob K (n + 1) (hc (vtx σ) θ) τ) := fun τ => by
      have e := cone_htpy K (vtx σ) (n + 1) θ τ
      show cob K (n + 1 + 1) θ (vtx σ :: τ) = K.add (θ τ) (K.neg (cob K (n + 1) (hc (vtx σ) θ) τ))
      rw [← e]; lib_ring
    -- unfold Hs (n+1) (δθ) σ and use the cone formula
    have eH : Hs K Ts vtx (n + 1) (cob K (n + 1 + 1) θ) σ
        = sub K (sub K (sub K (Ts (n + 1) θ σ) (Ts (n + 1) (cob K (n + 1) (hc (vtx σ) θ)) σ))
            (sub K (θ σ) (cob K (n + 1) (hc (vtx σ) θ) σ)))
          (sub K (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n θ (del σ i))) (rng (n + 2)))
            (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (cob K (n + 1) (hc (vtx σ) θ)) (del σ i))) (rng (n + 2)))) := by
      show sub K (sub K (Ts (n + 1) (hc (vtx σ) (cob K (n + 1 + 1) θ)) σ) (hc (vtx σ) (cob K (n + 1 + 1) θ) σ))
          (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) (cob K (n + 1 + 1) θ)) (del σ i))) (rng (n + 2))) = _
      rw [hext (n + 1) _ _ hv σ, hsub, hv σ]
      rw [← sum_sub_lin K]
      exact congrArg (sub K _) (sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K i) (Hs K Ts vtx n (hc (vtx σ) (cob K (n + 1 + 1) θ)) (del σ i))
          = K.mul (sg K i) (sub K (Hs K Ts vtx n θ (del σ i)) (Hs K Ts vtx n (cob K (n + 1) (hc (vtx σ) θ)) (del σ i)))
        rw [hs_ext K Ts vtx hext n _ _ hv (del σ i), hs_sub K Ts vtx hsub]) _)
    -- the faces: IH at each face with θ_v
    have eF : sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n (cob K (n + 1) (hc (vtx σ) θ)) (del σ i))) (rng (n + 2))
        = sub K (sum (toSemi K) (fun i => K.mul (sg K i) (sub K (Ts n (hc (vtx σ) θ) (del σ i)) (hc (vtx σ) θ (del σ i))))
            (rng (n + 2)))
          (sum (toSemi K) (fun i => K.mul (sg K i) (Lo K Ts vtx n (hc (vtx σ) θ) (del σ i))) (rng (n + 2))) := by
      rw [← sum_sub_lin K]
      exact sum_ext_lt K _ _ (n + 2) (fun i hi => by
        have hl : (del σ i).length = n + 1 := Nat.succ.inj ((len_del σ i (by rw [h]; exact hi)).trans h)
        have ih := htpy n (hc (vtx σ) θ) (del σ i) hl
        show K.mul (sg K i) _ = K.mul (sg K i) (sub K _ _)
        rw [ih]
        show K.mul (sg K i) _ = K.mul (sg K i) (K.add (K.add _ _) (K.neg _))
        lib_ring)
    have eT : Ts (n + 1) (cob K (n + 1) (hc (vtx σ) θ)) σ
        = sum (toSemi K) (fun i => K.mul (sg K i) (Ts n (hc (vtx σ) θ) (del σ i))) (rng (n + 2)) :=
      hcob n (hc (vtx σ) θ) σ h
    have eC : cob K (n + 1) (hc (vtx σ) θ) σ
        = sum (toSemi K) (fun i => K.mul (sg K i) (hc (vtx σ) θ (del σ i))) (rng (n + 2)) := rfl
    rw [eH, eF, sum_sub_lin K, sum_lo_zero K Ts vtx n (hc (vtx σ) θ) σ, eT, eC]
    show _ = K.add _ (sum (toSemi K) (fun i => K.mul (sg K i) (Hs K Ts vtx n θ (del σ i))) (rng (n + 2)))
    unfold LibRing.sub
    lib_ring

end LibAcycHtpy

#print axioms LibAcycHtpy.len_del
#print axioms LibAcycHtpy.hs_ext
#print axioms LibAcycHtpy.hs_sub
#print axioms LibAcycHtpy.htpy
