/-
  lib/Prism.lean — T46 shared library: the prism homotopy between the pull-backs along two vertex maps f, g
  (agent1 SC S4: homotopy invariance of simplicial cohomology). On ordered simplices σ = (v_0, …, v_n):
      prism σ i = (f v_0, …, f v_i, g v_i, …, g v_n),     (P_N φ)(σ) = Σ_(i<N) (−1)^i φ(prism σ i)
    del_app_l, del_app_r          faces of a concatenation
    del_prism_eq, del_prism_succ  deleting at the switch gives the mixed simplices (f v_0 … f v_(i−1), g v_i … g v_n)
    del_prism_lo, del_prism_hi    deleting before or after the switch gives the prism of a face
    prism_htpy                    |σ| = n + 1 ⇒ (P δφ)(σ) + (δ P φ)(σ) = φ(g σ) − φ(f σ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrismSum
import lib.SimpCochainMap

namespace LibPrism
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCobCob LibPrismSum LibSimpCochainMap

theorem len_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

theorem len_take' {α : Type} : ∀ (k : Nat) (l : List α), k ≤ l.length → (l.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (len_take' k l (Nat.le_of_succ_le_succ h))

theorem del_app_l {α : Type} : ∀ (A B : List α) (j : Nat), j < A.length → del (A ++ B) j = del A j ++ B
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | x :: A, B, j + 1, h => congrArg (x :: ·) (del_app_l A B j (Nat.lt_of_succ_lt_succ h))

theorem del_app_r {α : Type} : ∀ (A B : List α) (k : Nat), del (A ++ B) (A.length + k) = A ++ del B k
  | [], _, k => by show del _ (0 + k) = _; rw [Nat.zero_add]; rfl
  | x :: A, B, k => by
    show del (x :: (A ++ B)) (A.length + 1 + k) = x :: (A ++ del B k)
    rw [show A.length + 1 + k = (A.length + k) + 1 by lib_nat]
    exact congrArg (x :: ·) (del_app_r A B k)

theorem drop_len {α : Type} : ∀ l : List α, l.drop l.length = []
  | [] => rfl
  | _ :: l => drop_len l

theorem app_nil' {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (app_nil' l)

section
variable (f g : Nat → Nat)

def prism (σ : List Nat) (i : Nat) : List Nat := (σ.take (i + 1)).map f ++ (σ.drop i).map g

def mix (σ : List Nat) (i : Nat) : List Nat := (σ.take i).map f ++ (σ.drop i).map g

theorem len_front (σ : List Nat) (i : Nat) (hi : i < σ.length) : ((σ.take (i + 1)).map f).length = i + 1 := by
  rw [len_map']; exact len_take' (i + 1) σ hi

theorem del_prism_eq (σ : List Nat) (i : Nat) (hi : i < σ.length) : del (prism f g σ i) i = mix f g σ i := by
  show del ((σ.take (i + 1)).map f ++ (σ.drop i).map g) i = (σ.take i).map f ++ (σ.drop i).map g
  rw [del_app_l _ _ i (by rw [len_front f σ i hi]; exact Nat.lt_succ_self i), del_map, del_take]

theorem del_prism_succ (σ : List Nat) (i : Nat) (hi : i < σ.length) : del (prism f g σ i) (i + 1) = mix f g σ (i + 1) := by
  show del ((σ.take (i + 1)).map f ++ (σ.drop i).map g) (i + 1) = (σ.take (i + 1)).map f ++ (σ.drop (i + 1)).map g
  have e := del_app_r ((σ.take (i + 1)).map f) ((σ.drop i).map g) 0
  rw [len_front f σ i hi] at e
  rw [e, del_map, del_drop0]

theorem del_prism_lo (σ : List Nat) (j i' : Nat) (hj : j ≤ i') (hi : i' + 1 < σ.length) :
    del (prism f g σ (i' + 1)) j = prism f g (del σ j) i' := by
  show del ((σ.take (i' + 1 + 1)).map f ++ (σ.drop (i' + 1)).map g) j
    = ((del σ j).take (i' + 1)).map f ++ ((del σ j).drop i').map g
  rw [del_app_l _ _ j (by rw [len_front f σ (i' + 1) hi]; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_le hj)), del_map,
    take_del i' j σ (Nat.lt_succ_of_le hj), drop_del i' j σ (Nat.lt_succ_of_le hj)]

theorem del_prism_hi (σ : List Nat) (i k : Nat) (hi : i < σ.length) :
    del (prism f g σ i) (i + k + 2) = prism f g (del σ (i + k + 1)) i := by
  show del ((σ.take (i + 1)).map f ++ (σ.drop i).map g) (i + k + 2)
    = ((del σ (i + k + 1)).take (i + 1)).map f ++ ((del σ (i + k + 1)).drop i).map g
  have e := del_app_r ((σ.take (i + 1)).map f) ((σ.drop i).map g) (k + 1)
  rw [len_front f σ i hi] at e
  rw [show i + k + 2 = i + 1 + (k + 1) by lib_nat, e, del_map, show i + k + 1 = k + (i + 1) by lib_nat,
    take_del_hi k i σ, drop_del_hi k i σ]

end

variable {R : Type} (K : CRing R) (f g : Nat → Nat)

/-- The prism operator with N terms. -/
def P (N : Nat) (φ : List Nat → R) : List Nat → R :=
  fun σ => sum (toSemi K) (fun i => K.mul (sg K i) (φ (prism f g σ i))) (rng N)

/-- **The prism homotopy**: P δ + δ P = g^* − f^* on simplices with n + 1 vertices. -/
theorem prism_htpy (n : Nat) (φ : List Nat → R) (σ : List Nat) (hσ : σ.length = n + 1) :
    K.add (P K f g (n + 1) (cob K (n + 1) φ) σ) (cob K n (P K f g n φ) σ)
      = sub K (φ (σ.map g)) (φ (σ.map f)) := by
  have hA : P K f g (n + 1) (cob K (n + 1) φ) σ = SA K (fun i j => φ (del (prism f g σ i) j)) n :=
    sum_ext (toSemi K) _ _ (fun i => by
      refine Eq.trans (mul_sum (toSemi K) (sg K i) (fun j => K.mul (sg K j) (φ (del (prism f g σ i) j))) _) ?_
      exact sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K i) (K.mul (sg K j) (φ (del (prism f g σ i) j)))
          = K.mul (K.mul (sg K i) (sg K j)) (φ (del (prism f g σ i) j)); lib_ring) _) _
  have hB : cob K n (P K f g n φ) σ = SB K (fun j i => φ (prism f g (del σ j) i)) n :=
    sum_ext (toSemi K) _ _ (fun j => by
      refine Eq.trans (mul_sum (toSemi K) (sg K j) (fun i => K.mul (sg K i) (φ (prism f g (del σ j) i))) _) ?_
      exact sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K j) (K.mul (sg K i) (φ (prism f g (del σ j) i)))
          = K.mul (K.mul (sg K j) (sg K i)) (φ (prism f g (del σ j) i)); lib_ring) _) _
  rw [hA, hB]
  have e := prism_sum K (fun i j => φ (del (prism f g σ i) j)) (fun j i => φ (prism f g (del σ j) i))
    (fun i => φ (mix f g σ i)) n
    (fun i hi => by show φ (del (prism f g σ i) i) = φ (mix f g σ i); rw [del_prism_eq f g σ i (hσ ▸ hi)])
    (fun i hi => by show φ (del (prism f g σ i) (i + 1)) = φ (mix f g σ (i + 1)); rw [del_prism_succ f g σ i (hσ ▸ hi)])
    (fun j i' hj hi => by
      show φ (del (prism f g σ (i' + 1)) j) = φ (prism f g (del σ j) i')
      rw [del_prism_lo f g σ j i' hj (by rw [hσ]; exact Nat.succ_lt_succ hi)])
    (fun i k hk => by
      show φ (del (prism f g σ i) (i + k + 2)) = φ (prism f g (del σ (i + k + 1)) i)
      rw [del_prism_hi f g σ i k (by rw [hσ]; exact Nat.lt_of_le_of_lt (Nat.le_add_right i (k + 1)) hk)])
  rw [e]
  have m0 : mix f g σ 0 = σ.map g := rfl
  have mn : mix f g σ (n + 1) = σ.map f := by
    show (σ.take (n + 1)).map f ++ (σ.drop (n + 1)).map g = σ.map f
    rw [← hσ, take_len, drop_len]; exact app_nil' _
  rw [m0, mn]

end LibPrism

#print axioms LibPrism.del_app_l
#print axioms LibPrism.del_app_r
#print axioms LibPrism.del_prism_eq
#print axioms LibPrism.del_prism_succ
#print axioms LibPrism.del_prism_lo
#print axioms LibPrism.del_prism_hi
#print axioms LibPrism.prism_htpy
