/-
  ym/Expand — T45, cycle 47 (Lad2, any finite gauge group): polymer expansion of the plaquette product and the
  dependence of products on link sets.

  Plaquette i has weight c + f i (c a constant, f i the fluctuation). prodW (PosRatio) is the product over a mask.
    expand          Π_{i ∈ M} (c + f_i) = Σ_{S ⊆ M} c^{|M \ S|} Π_{i ∈ S} f_i
    prodW_or        Π_{A ∪ D} f = Π_A f · Π_D f                      (A, D disjoint)
    depOn_mono      F depends on S, S ⊆ S'  ⇒  F depends on S'
    depOn_mul       F on S, H on T  ⇒  F·H on S ∪ T
    depOn_prodW     each f_i depends on sp_i  ⇒  Π_{i ∈ A} f_i depends on ⋃_{i ∈ A} sp_i

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Signed

namespace Expand

open YMChain LinkIntegral MaskSum Closure Factor Seeds Count Indep PosRatio Ratio

variable {R : Type} (K : DetChain.CRing R) {G : Type}

/-- **Polymer expansion over a mask.** -/
theorem expand (c : R) (f : Nat → List G → R) (x : List G) : ∀ (k : Nat) (M : List Bool),
    prodW K (fun i x => K.add c (f i x)) k M x
      = sumK K (fun S => if andB S M = S then K.mul (pwR K c (cnt (andB M (notB S)))) (prodW K f k S x) else K.zero)
          (bools M.length)
  | _, [] => by
    show K.one = K.add (if ([] : List Bool) = [] then K.mul (pwR K c (cnt ([] : List Bool))) (prodW K f _ [] x) else K.zero) K.zero
    rw [ip rfl, DetChain.add_zero']
    show K.one = K.mul K.one K.one
    rw [K.one_mul]
  | k, b :: M => by
    show K.mul (if b = true then K.add c (f k x) else K.one) (prodW K (fun i x => K.add c (f i x)) (k + 1) M x)
      = sumK K _ ((bools M.length).map (List.cons true) ++ (bools M.length).map (List.cons false))
    rw [expand c f x (k + 1) M, sumK_app, MaskSum.sumK_map, MaskSum.sumK_map]
    cases b with
    | true =>
      show K.mul (K.add c (f k x)) _ = _
      rw [K.mul_comm, K.distrib, K.mul_comm, K.mul_comm _ (f k x), mul_sumK, mul_sumK, K.add_comm]
      congr 1
      · refine sumK_ext K _ _ (fun S => ?_) _
        show _ = (if true :: andB S M = true :: S then
          K.mul (pwR K c (cnt (andB M (notB S)))) (K.mul (f k x) (prodW K f (k + 1) S x)) else K.zero)
        rw [GPerm.if_cons]
        by_cases e : andB S M = S
        · rw [ip e, ip e, ← K.mul_assoc, K.mul_comm (f k x), K.mul_assoc]
        · rw [ineg e, ineg e, DetChain.mul_zero]
      · refine sumK_ext K _ _ (fun S => ?_) _
        show _ = (if false :: andB S M = false :: S then
          K.mul (pwR K c (cnt (andB M (notB S)) + 1)) (K.mul K.one (prodW K f (k + 1) S x)) else K.zero)
        rw [GPerm.if_cons]
        by_cases e : andB S M = S
        · rw [ip e, ip e, K.one_mul]
          show K.mul c (K.mul (pwR K c (cnt (andB M (notB S)))) (prodW K f (k + 1) S x))
            = K.mul (K.mul (pwR K c (cnt (andB M (notB S)))) c) (prodW K f (k + 1) S x)
          rw [K.mul_comm (pwR K c _) c, K.mul_assoc]
        · rw [ineg e, ineg e, DetChain.mul_zero]
    | false =>
      show K.mul K.one _ = _
      rw [K.one_mul]
      have e1 : sumK K (fun S => if andB (true :: S) (false :: M) = true :: S then
          K.mul (pwR K c (cnt (andB (false :: M) (notB (true :: S))))) (prodW K f k (true :: S) x) else K.zero)
          (bools M.length) = K.zero :=
        (sumK_ext K _ _ (fun S => ineg (fun e => Bool.noConfusion (List.head_eq_of_cons_eq e))) _).trans (sum_zero K _)
      rw [e1, K.zero_add]
      refine sumK_ext K _ _ (fun S => ?_) _
      show _ = (if false :: andB S M = false :: S then
        K.mul (pwR K c (cnt (andB M (notB S)))) (K.mul K.one (prodW K f (k + 1) S x)) else K.zero)
      rw [GPerm.if_cons]
      by_cases e : andB S M = S
      · rw [ip e, ip e, K.one_mul]
      · rw [ineg e, ineg e]

theorem prodW_or (f : Nat → List G → R) (x : List G) : ∀ (k : Nat) (A D : List Bool), A.length = D.length → disjM A D →
    prodW K f k (orB A D) x = K.mul (prodW K f k A x) (prodW K f k D x)
  | _, [], [], _, _ => (K.one_mul _).symm
  | _, [], _ :: _, h, _ => absurd h Nat.noConfusion
  | _, _ :: _, [], h, _ => absurd h Nat.noConfusion
  | k, a :: A, d :: D, h, hd => by
    show K.mul (if (a || d) = true then f k x else K.one) (prodW K f (k + 1) (orB A D) x)
      = K.mul (K.mul (if a = true then f k x else K.one) (prodW K f (k + 1) A x))
          (K.mul (if d = true then f k x else K.one) (prodW K f (k + 1) D x))
    rw [prodW_or f x (k + 1) A D (Nat.succ.inj h) hd.2]
    have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
      rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
    rw [mul4]
    congr 1
    cases a <;> cases d
    · show K.one = K.mul K.one K.one; rw [K.one_mul]
    · show f k x = K.mul K.one (f k x); rw [K.one_mul]
    · show f k x = K.mul (f k x) K.one; rw [K.mul_comm, K.one_mul]
    · exact absurd ⟨rfl, rfl⟩ hd.1

theorem depOn_mono (S S' : List Bool) (F : List G → R) (hS : leB S S') (h : depOn S F) : depOn S' F :=
  fun c c' hcc => h c c' (fun l hl => hcc l (of_leB S S' hS l hl))

theorem depOn_mul (S T : List Bool) (F H : List G → R) (hl : S.length = T.length) (hF : depOn S F) (hH : depOn T H) :
    depOn (orB S T) (fun c => K.mul (F c) (H c)) := fun c c' hcc => by
  show K.mul (F c) (H c) = K.mul (F c') (H c')
  rw [hF c c' (fun l hl' => hcc l (by rw [Cluster.nth_orB S T l hl, hl']; rfl)),
    hH c c' (fun l hl' => hcc l (by rw [Cluster.nth_orB S T l hl, hl', Bool.or_true]))]

/-- Union of the supports `sp i` of the plaquettes selected by `A` (index offset `k`), as a mask of length `L`. -/
def uSupp (L : Nat) (sp : Nat → List Bool) : Nat → List Bool → List Bool
  | _, [] => fz L
  | k, true :: A => orB (sp k) (uSupp L sp (k + 1) A)
  | k, false :: A => uSupp L sp (k + 1) A

theorem len_uSupp (L : Nat) (sp : Nat → List Bool) (hsp : ∀ i, (sp i).length = L) :
    ∀ (k : Nat) (A : List Bool), (uSupp L sp k A).length = L
  | _, [] => len_fz L
  | k, true :: A => len_orB L _ _ (hsp k) (len_uSupp L sp hsp (k + 1) A)
  | k, false :: A => len_uSupp L sp hsp (k + 1) A

theorem depOn_const (S : List Bool) (x : R) : depOn S (fun _ : List G => x) := fun _ _ _ => rfl

theorem depOn_prodW (L : Nat) (sp : Nat → List Bool) (hsp : ∀ i, (sp i).length = L) (f : Nat → List G → R)
    (hf : ∀ i, depOn (sp i) (f i)) : ∀ (k : Nat) (A : List Bool), depOn (uSupp L sp k A) (prodW K f k A)
  | _, [] => fun _ _ _ => rfl
  | k, true :: A => by
    have := depOn_mul K (sp k) (uSupp L sp (k + 1) A) (f k) (prodW K f (k + 1) A)
      ((hsp k).trans (len_uSupp L sp hsp (k + 1) A).symm) (hf k) (depOn_prodW L sp hsp f hf (k + 1) A)
    intro c c' hcc
    show K.mul (if true = true then f k c else K.one) _ = K.mul (if true = true then f k c' else K.one) _
    exact this c c' hcc
  | k, false :: A => by
    intro c c' hcc
    show K.mul K.one (prodW K f (k + 1) A c) = K.mul K.one (prodW K f (k + 1) A c')
    rw [depOn_prodW L sp hsp f hf (k + 1) A c c' hcc]

end Expand

#print axioms Expand.expand
#print axioms Expand.prodW_or
#print axioms Expand.depOn_mul
#print axioms Expand.depOn_prodW
