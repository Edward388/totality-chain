/-
  ym/PolyBound — T45, cycle 50 (Lad2, any finite gauge group): the three bounds behind the non-abelian area law.

    cfg_count      Σ_x b over all fields = |G|^L · b
    prodW_bnd      −ε ≤ f_i ≤ ε  ⇒  −ε^|A| ≤ Π_{i∈A} f_i ≤ ε^|A|
    aW_bnd         −Kχ ≤ χ ≤ Kχ also  ⇒  −|G|^L Kχ ε^|A| ≤ aW(A) ≤ |G|^L Kχ ε^|A|
    Z0_ratio       m ≤ c₀ + f_i, κ m = 1  ⇒  Z0(M ∖ X) ≤ κ^{|M ∩ X|} Z0(M)          (PosRatio)
    cnt_Xm         |X(A)| ≤ |A| + s + Dg |A|     (s = plaquettes touching the loop, Dg = plaquettes touching one)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Poly

namespace PolyBound

open YMChain LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Approx Poly Signed

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem cfg_count (els : List G) (b : R) : ∀ L, sumK K (fun _ => b) (cfgs els L) = K.mul (pwN K (natR K els.length) L) b
  | 0 => by show K.add b K.zero = K.mul K.one b; rw [DetChain.add_zero', K.one_mul]
  | L + 1 => by
    rw [MeanZero.split_cfg, sumK_ext K _ _ (fun g => cfg_count els b L), sum_const]
    show K.mul (natR K els.length) (K.mul (pwN K (natR K els.length) L) b)
      = K.mul (K.mul (natR K els.length) (pwN K (natR K els.length) L)) b
    rw [K.mul_assoc]

theorem cnt_orB_le : ∀ x y : List Bool, cnt (orB x y) ≤ cnt x + cnt y
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: x, b :: y => by
    have ih := cnt_orB_le x y
    cases a <;> cases b
    · exact ih
    · exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt x + 1 + cnt y; rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt x + 1 + (cnt y + 1); rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

theorem cnt_map_or (σ τ : List Nat → Bool) : ∀ Q : List (List Nat),
    cnt (Q.map (fun q => σ q || τ q)) ≤ cnt (Q.map σ) + cnt (Q.map τ)
  | [] => Nat.zero_le _
  | q :: Q => by
    have ih := cnt_map_or σ τ Q
    show cnt ((σ q || τ q) :: Q.map _) ≤ cnt (σ q :: Q.map σ) + cnt (τ q :: Q.map τ)
    cases σ q <;> cases τ q
    · exact ih
    · exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt _ + 1 + cnt _; rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt _ + 1 + (cnt _ + 1); rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

theorem cnt_map_false (Q : List (List Nat)) : cnt (Q.map (fun _ => false)) = 0 := by
  induction Q with
  | nil => rfl
  | cons _ Q ih => exact ih

/-- `|{q ∈ Q : q touches some plaquette of A}| ≤ Dg |A|`. -/
theorem cnt_anyT (Q : List (List Nat)) (Dg : Nat) : ∀ (P : List (List Nat)) (A : List Bool),
    (∀ p, memL p P → cnt (Q.map (fun q => touch q p)) ≤ Dg) →
    cnt (Q.map (fun q => anyT P A q)) ≤ Dg * cnt A
  | [], A, _ => by rw [show (fun q => anyT [] A q) = (fun _ => false) from rfl, cnt_map_false]; exact Nat.zero_le _
  | _ :: _, [], _ => by
    rw [show (fun q => anyT (_ :: _) [] q) = (fun _ => false) from rfl, cnt_map_false]
    exact Nat.zero_le _
  | p :: P, a :: A, hdeg => by
    have ih := cnt_anyT Q Dg P A (fun p' hp' => hdeg p' (Or.inr hp'))
    have e : (fun q => anyT (p :: P) (a :: A) q) = (fun q => (a && touch q p) || anyT P A q) := rfl
    rw [e]
    refine Nat.le_trans (cnt_map_or (fun q => a && touch q p) (fun q => anyT P A q) Q) ?_
    cases a
    · rw [show (fun q => false && touch q p) = (fun _ => false) from rfl, cnt_map_false, Nat.zero_add]
      exact ih
    · show cnt (Q.map (fun q => true && touch q p)) + _ ≤ Dg * (cnt A + 1)
      rw [show (fun q => true && touch q p) = (fun q => touch q p) from rfl, Nat.mul_succ, Nat.add_comm (Dg * cnt A)]
      exact Nat.add_le_add (hdeg p (Or.inl rfl)) ih

theorem cnt_Xm (n : List Nat) (P : List (List Nat)) (A : List Bool) (Dg : Nat)
    (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg) :
    cnt (Xm n P A) ≤ cnt A + cnt (P.map (fun q => touch q n)) + Dg * cnt A := by
  refine Nat.le_trans (cnt_orB_le _ _) ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (cnt_map_or _ _ P) (Nat.add_le_add_left (cnt_anyT P Dg P A hdeg) _)) _

variable (O : ORing K)

theorem prodW_bnd (f : Nat → List G → R) (ε : R) (he : O.le K.zero ε) (h1 : O.le K.zero K.one)
    (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε) (x : List G) : ∀ (k : Nat) (A : List Bool),
    O.le (K.neg (pwR K ε (cnt A))) (prodW K f k A x) ∧ O.le (prodW K f k A x) (pwR K ε (cnt A))
  | _, [] => by
    have e0 : O.le (K.neg K.one) K.one := O.le_trans _ _ _ (by
      have := neg_le_neg K O _ _ h1
      have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      rw [e] at this; exact this) h1
    exact ⟨e0, O.le_refl _⟩
  | k, true :: A => by
    have ih := prodW_bnd f ε he h1 hf x (k + 1) A
    have b := bnd_mul K O (f k x) (prodW K f (k + 1) A x) ε (pwR K ε (cnt A)) he (AreaLower.pw_nn K O ε he h1 _) (hf k x) ih
    show O.le (K.neg (K.mul (pwR K ε (cnt A)) ε)) (K.mul (f k x) (prodW K f (k + 1) A x)) ∧
      O.le (K.mul (f k x) (prodW K f (k + 1) A x)) (K.mul (pwR K ε (cnt A)) ε)
    rw [K.mul_comm (pwR K ε (cnt A)) ε]
    exact b
  | k, false :: A => by
    have ih := prodW_bnd f ε he h1 hf x (k + 1) A
    show O.le _ (K.mul K.one _) ∧ O.le (K.mul K.one _) _
    rw [K.one_mul]; exact ih

theorem aW_bnd (els : List G) (L : Nat) (f : Nat → List G → R) (χ : List G → R) (ε Kχ : R)
    (he : O.le K.zero ε) (hK : O.le K.zero Kχ) (h1 : O.le K.zero K.one)
    (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε) (hχ : ∀ x, O.le (K.neg Kχ) (χ x) ∧ O.le (χ x) Kχ)
    (A : List Bool) :
    O.le (K.neg (K.mul (pwN K (natR K els.length) L) (K.mul Kχ (pwR K ε (cnt A))))) (aW K els L f χ A) ∧
      O.le (aW K els L f χ A) (K.mul (pwN K (natR K els.length) L) (K.mul Kχ (pwR K ε (cnt A)))) := by
  have bs := bnd_sum K O (fun x => K.mul (χ x) (prodW K f 0 A x)) (fun _ => K.mul Kχ (pwR K ε (cnt A))) (cfgs els L)
    (fun x _ => bnd_mul K O _ _ _ _ hK (AreaLower.pw_nn K O ε he h1 _) (hχ x) (prodW_bnd K O f ε he h1 hf x 0 A))
  rw [cfg_count] at bs
  exact bs

theorem Z0_ratio (els : List G) (L : Nat) (f : Nat → List G → R) (c0 m κ : R) (h1 : O.le K.zero K.one)
    (hm : O.le K.zero m) (hm1 : O.le m K.one) (hκ : O.le K.zero κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (M X : List Bool) (hl : M.length = X.length) :
    O.le (Z0 K els L f c0 (andB M (notB X))) (K.mul (pwR K κ (cnt (andB M X))) (Z0 K els L f c0 M)) := by
  have r := (ratio_pos K O els L (fun i x => K.add c0 (f i x)) m K.one h1 hm hm1 h1 hw hw1 M X hl).1
  have r' := O.mul_le_mul_right _ _ _ r (AreaLower.pw_nn K O κ hκ h1 (cnt (andB M X)))
  have e1 : ∀ k, K.mul (pwR K m k) (pwR K κ k) = K.one := by
    intro k
    rw [← GKS2.pwR_mul, K.mul_comm m κ, hκm]
    exact pw_one' K k
  rw [K.mul_assoc, e1, K.mul_comm _ K.one, K.one_mul] at r'
  show O.le (sumK K _ _) (K.mul _ (sumK K _ _))
  rw [K.mul_comm]
  exact r'

end PolyBound

#print axioms PolyBound.cfg_count
#print axioms PolyBound.cnt_anyT
#print axioms PolyBound.cnt_Xm
#print axioms PolyBound.prodW_bnd
#print axioms PolyBound.aW_bnd
#print axioms PolyBound.Z0_ratio
