/-
  ym/Vanish — T45, cycle 52 (Lad2, any finite gauge group): polymers with a singly covered link have zero weight.

    prodW_pick       i ∈ A  ⇒  Π_{j∈A} f_j = f_i · Π_{j∈A∖i} f_j
    vanish_plaq      link l lies in plaquette i ∈ A, in no other plaquette of A and not in the loop, and f_i has
                     mean zero along l  ⇒  aW(A) = 0
    vanish_loop      link l lies in the loop and in no plaquette of A, and χ has mean zero along l  ⇒  aW(A) = 0
  So aW(A) ≠ 0 forces every link of A ∪ W to be covered at least twice; the least size of such an A is the area of W.
  With AreaG.area_G this gives the area law for every finite gauge group with only the double-cover count assumed.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaG

namespace Vanish

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed
  PolyBound MeanZero

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem prodW_pick (f : Nat → List G → R) (x : List G) : ∀ (k : Nat) (A : List Bool) (i : Nat), i < A.length →
    nthB A i = true → prodW K f k A x = K.mul (f (k + i) x) (prodW K f k (upd A i false) x)
  | _, [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | k, true :: A, 0, _, _ => by
    show K.mul (f k x) (prodW K f (k + 1) A x) = K.mul (f (k + 0) x) (K.mul K.one (prodW K f (k + 1) A x))
    rw [K.one_mul]; rfl
  | _, false :: _, 0, _, h => absurd h Bool.noConfusion
  | k, a :: A, i + 1, hi, h => by
    show K.mul (if a = true then f k x else K.one) (prodW K f (k + 1) A x)
      = K.mul (f (k + (i + 1)) x) (K.mul (if a = true then f k x else K.one) (prodW K f (k + 1) (upd A i false) x))
    rw [prodW_pick f x (k + 1) A i (Nat.lt_of_succ_lt_succ hi) h, Nat.succ_add, ← Nat.add_succ]
    rw [← K.mul_assoc, K.mul_comm (if a = true then f k x else K.one), K.mul_assoc]

theorem nth_upd' (x : List Bool) (v : Nat) (b : Bool) (i : Nat) (hv : v < x.length) (hiv : i ≠ v) :
    nthB (upd x v b) i = nthB x i := by
  rw [nth_upd x v b i hv, ineg hiv]

/-- **A plaquette alone on a link kills the polymer.** -/
theorem vanish_plaq (els : List G) (L : Nat) (P : List (List Nat)) (n : List Nat) (f : Nat → List G → R)
    (χ : List G → R) (hn : n.length = L)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L P i) (f i))
    (A : List Bool) (hA : A.length = P.length) (i l : Nat) (hi : i < P.length) (hAi : nthB A i = true) (hl : l < L)
    (hnl : nthB (n.map nzb) l = false)
    (hother : ∀ j, j < P.length → j ≠ i → nthB A j = true → nthB (spP L P j) l = false)
    (hmz : ∀ c, sumK K (fun g => f i (setG c l g)) els = K.zero) :
    aW K els L f χ A = K.zero := by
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
        show False
        have : nthB (upd A i false) i = false := by rw [nth_upd A i false i (by rw [hA]; exact hi), ip rfl]
        rw [this] at hA'j; exact Bool.noConfusion hA'j
      have hAj : nthB A j = true := by rw [← nth_upd' A i false j (by rw [hA]; exact hi) hji]; exact hA'j
      rw [hother j hjP hji hAj] at hsj
      exact absurd hsj Bool.noConfusion
  have hH : depOn T (fun x => K.mul (χ x) (prodW K f 0 A' x)) :=
    depOn_mul K _ _ χ _ (hsn.trans (len_uSupp L _ hsp 0 A').symm) hχd (depOn_prodW K L _ hsp f hfd 0 A')
  have sc := single_cover K els L l T (f i) (fun x => K.mul (χ x) (prodW K f 0 A' x)) hl hT hH hmz
  show sumK K (fun x => K.mul (χ x) (prodW K f 0 A x)) (cfgs els L) = K.zero
  rw [← sc]
  refine sumK_ext K _ _ (fun x => ?_) _
  rw [prodW_pick K f x 0 A i (by rw [hA]; exact hi) hAi, Nat.zero_add, ← K.mul_assoc, K.mul_comm (χ x), K.mul_assoc]

/-- **The loop alone on a link kills the polymer.** -/
theorem vanish_loop (els : List G) (L : Nat) (P : List (List Nat)) (f : Nat → List G → R)
    (χ : List G → R) (hfd : ∀ i, depOn (spP L P i) (f i))
    (A : List Bool) (hA : A.length = P.length) (l : Nat) (hl : l < L)
    (hnone : ∀ j, j < P.length → nthB A j = true → nthB (spP L P j) l = false)
    (hmz : ∀ c, sumK K (fun g => χ (setG c l g)) els = K.zero) :
    aW K els L f χ A = K.zero := by
  have hsp : ∀ j, (spP L P j).length = L := fun j => len_padB L _
  let T := uSupp L (spP L P) 0 A
  have hT : nthB T l = false := by
    cases e : nthB (uSupp L (spP L P) 0 A) l with
    | false => rfl
    | true =>
      obtain ⟨j, hj, hAj, hsj⟩ := uSupp_nth L (spP L P) hsp l 0 A e
      rw [Nat.zero_add, hnone j (by rw [← hA]; exact hj) hAj] at hsj
      exact absurd hsj Bool.noConfusion
  exact single_cover K els L l T χ (prodW K f 0 A) hl hT (depOn_prodW K L _ hsp f hfd 0 A) hmz

end Vanish

#print axioms Vanish.prodW_pick
#print axioms Vanish.vanish_plaq
#print axioms Vanish.vanish_loop
