/-
  ym/VanishH — T45, cycle 61 (Lad3 step 5, any compact group with a Haar structure): singly covered polymers vanish.

  As ym/Vanish, with the abstract partial integral: if link l lies in plaquette i ∈ A only (not in other plaquettes of
  A, not in the loop) and J l f_i = 0 (f_i has mean zero along l — for a class-function fluctuation of U_p with zero
  Haar mean this is translation invariance of Haar measure on the group), then aW(A) = 0; likewise for the loop alone.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaH

namespace VanishH

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  HaarStr HaarPoly Vanish

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : Haar K O G L)

theorem vanish_plaq_H (P : List (List Nat)) (n : List Nat) (f : Nat → List G → R) (χ : List G → R) (hn : n.length = L)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ)
    (A : List Bool) (hA : A.length = P.length) (i l : Nat) (hi : i < P.length) (hAi : nthB A i = true)
    (hnl : nthB (n.map nzb) l = false)
    (hother : ∀ j, j < P.length → j ≠ i → nthB A j = true → nthB (spP L P j) l = false)
    (hmz : ∀ c, H.J l (f i) c = K.zero) :
    aWH K O H f χ A = K.zero := by
  have hsp : ∀ j, (spP L P j).length = L := fun j => len_padB L _
  have hsn : (n.map nzb).length = L := (len_map' n).trans hn
  let A' := upd A i false
  let T := orB (n.map nzb) (uSupp L (spP L P) 0 A')
  have hT : nthB T l = false := by
    show nthB (orB (n.map nzb) (uSupp L (spP L P) 0 A')) l = false
    rw [Cluster.nth_orB _ _ l (hsn.trans (len_uSupp L _ hsp 0 A').symm), hnl, Bool.false_or]
    cases e : nthB (uSupp L (spP L P) 0 A') l with
    | false => rfl
    | true =>
      obtain ⟨j, hj, hA'j, hsj⟩ := uSupp_nth L (spP L P) hsp l 0 A' e
      rw [Nat.zero_add] at hsj
      have hjP : j < P.length := by rw [← hA, ← len_upd A i false]; exact hj
      have hji : j ≠ i := fun e' => by
        rw [e'] at hA'j
        have : nthB (upd A i false) i = false := by rw [nth_upd A i false i (by rw [hA]; exact hi), ip rfl]
        rw [this] at hA'j; exact Bool.noConfusion hA'j
      have hAj : nthB A j = true := by rw [← nth_upd' A i false j (by rw [hA]; exact hi) hji]; exact hA'j
      rw [hother j hjP hji hAj] at hsj
      exact absurd hsj Bool.noConfusion
  have hHd : depOn T (fun x => K.mul (χ x) (prodW K f 0 A' x)) :=
    depOn_mul K _ _ χ _ (hsn.trans (len_uSupp L _ hsp 0 A').symm) hχd (depOn_prodW K L _ hsp f hfd 0 A')
  have sc := single_cover_H K O H l T (f i) (fun x => K.mul (χ x) (prodW K f 0 A' x)) (hfa i)
    (H.adm_mul χ _ hχa (adm_prodW K O H f hfa 0 A')) hT hHd hmz
  show H.I (fun x => K.mul (χ x) (prodW K f 0 A x)) = K.zero
  rw [← sc]
  refine H.I_ext _ _ (fun x => ?_)
  rw [prodW_pick K f x 0 A i (by rw [hA]; exact hi) hAi, Nat.zero_add, ← K.mul_assoc, K.mul_comm (χ x), K.mul_assoc]

theorem vanish_loop_H (P : List (List Nat)) (f : Nat → List G → R) (χ : List G → R)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hfa : ∀ i, H.adm (f i)) (hχa : H.adm χ)
    (A : List Bool) (l : Nat)
    (hnone : ∀ j, j < P.length → nthB A j = true → nthB (spP L P j) l = false)
    (hA : A.length = P.length) (hmz : ∀ c, H.J l χ c = K.zero) :
    aWH K O H f χ A = K.zero := by
  have hsp : ∀ j, (spP L P j).length = L := fun j => len_padB L _
  have hT : nthB (uSupp L (spP L P) 0 A) l = false := by
    cases e : nthB (uSupp L (spP L P) 0 A) l with
    | false => rfl
    | true =>
      obtain ⟨j, hj, hAj, hsj⟩ := uSupp_nth L (spP L P) hsp l 0 A e
      rw [Nat.zero_add, hnone j (by rw [← hA]; exact hj) hAj] at hsj
      exact absurd hsj Bool.noConfusion
  exact single_cover_H K O H l _ χ (prodW K f 0 A) hχa (adm_prodW K O H f hfa 0 A) hT
    (depOn_prodW K L _ hsp f hfd 0 A) hmz

end VanishH

#print axioms VanishH.vanish_plaq_H
#print axioms VanishH.vanish_loop_H
