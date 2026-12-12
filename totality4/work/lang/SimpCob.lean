/-
  lang/SimpCob — SC_MAP step S4b, second piece: the simplicial coboundary and the Leibniz rule for the
  Alexander–Whitney cup product (lang/SimpCup), so that the cup product passes to cohomology.
  For a cochain φ and an ordered simplex σ, with del σ i the face without vertex i and sg i = (−1)^i,
      (δ_n φ)(σ) = Σ_(i<n+1) (−1)^i φ(del σ i)       (σ has n + 1 vertices),
      δ(φ ∪_p ψ) = δφ ∪_(p+1) ψ + (−1)^p φ ∪_p δψ    (leibniz; φ of degree p, ψ of degree q, σ of p + q + 2 vertices).
    del, sg, cob                     faces, signs, coboundary
    sum_ext_lt, sum_shift            finite sums over rng (lib/Sum)
    take_del, drop_del, take_del_hi, drop_del_hi, del_take, del_drop0     faces against front and back faces
    sg_add                            (−1)^(a+b) = (−1)^a (−1)^b
    leibniz
  Lean 4 core plus lang/SimpCup and lib/Sum; proofs by hand (lib_ring), no axioms.
-/
import lang.SimpCup
import lib.Sum

namespace SimpCob

open DetChain LibSum SimpCup

/-- the face of σ without vertex i. -/
def del {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: l, 0 => l
  | x :: l, i + 1 => x :: del l i

theorem nzero_add : ∀ b : Nat, 0 + b = b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nzero_add b)

theorem nadd_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nzero_add a).symm
  | b + 1 => (congrArg Nat.succ (nadd_comm a b)).trans (succ_add' b a).symm

/-- front faces: for i ≤ p, (del σ i).take (p+1) = del (σ.take (p+2)) i. -/
theorem take_del {α : Type} : ∀ (p i : Nat) (σ : List α), i < p + 1 → (del σ i).take (p + 1) = del (σ.take (p + 2)) i
  | _, _, [], _ => rfl
  | _, 0, _ :: _, _ => rfl
  | 0, _ + 1, _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | p + 1, i + 1, x :: l, h => congrArg (List.cons x) (take_del p i l (Nat.le_of_succ_le_succ h))

/-- back faces: for i ≤ p, (del σ i).drop p = σ.drop (p+1). -/
theorem drop_del {α : Type} : ∀ (p i : Nat) (σ : List α), i < p + 1 → (del σ i).drop p = σ.drop (p + 1)
  | p, _, [], _ => (drop_nil' p).trans (drop_nil' (p + 1)).symm
  | _, 0, _ :: _, _ => rfl
  | 0, _ + 1, _ :: _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | p + 1, i + 1, _ :: l, h => drop_del p i l (Nat.le_of_succ_le_succ h)

/-- for a vertex beyond p the front face is untouched. -/
theorem take_del_hi {α : Type} (j : Nat) : ∀ (p : Nat) (σ : List α), (del σ (j + (p + 1))).take (p + 1) = σ.take (p + 1)
  | _, [] => rfl
  | 0, _ :: _ => rfl
  | p + 1, x :: l => congrArg (List.cons x) (take_del_hi j p l)

/-- for a vertex beyond p the back face loses vertex j + 1 (counted from vertex p). -/
theorem drop_del_hi {α : Type} (j : Nat) : ∀ (p : Nat) (σ : List α), (del σ (j + (p + 1))).drop p = del (σ.drop p) (j + 1)
  | 0, _ => rfl
  | p + 1, [] => by
    show ([] : List α).drop (p + 1) = del (([] : List α).drop (p + 1)) (j + 1)
    rfl
  | p + 1, _ :: l => drop_del_hi j p l

/-- the last vertex of a front face: del (σ.take (p+1)) p = σ.take p. -/
theorem del_take {α : Type} : ∀ (p : Nat) (σ : List α), del (σ.take (p + 1)) p = σ.take p
  | _, [] => by
    show ([] : List α) = ([] : List α).take _
    exact (take_nil' _).symm
  | 0, _ :: _ => rfl
  | p + 1, x :: l => congrArg (List.cons x) (del_take p l)

/-- the first vertex of a back face: del (σ.drop p) 0 = σ.drop (p+1). -/
theorem del_drop0 {α : Type} : ∀ (p : Nat) (σ : List α), del (σ.drop p) 0 = σ.drop (p + 1)
  | p, [] => by
    exact congrArg (fun l => del l 0) (drop_nil' p)
  | 0, _ :: _ => rfl
  | p + 1, _ :: l => del_drop0 p l

variable {R : Type} (K : CRing R)

/-- (−1)^i. -/
def sg : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (sg n)

theorem sg_add (a : Nat) : ∀ b : Nat, sg K (a + b) = K.mul (sg K a) (sg K b)
  | 0 => by show sg K a = K.mul (sg K a) K.one; lib_ring
  | b + 1 => by
    show K.neg (sg K (a + b)) = K.mul (sg K a) (K.neg (sg K b))
    rw [sg_add a b]; lib_ring

/-- the coboundary: (δ_n φ)(σ) = Σ_(i<n+1) (−1)^i φ(del σ i). -/
def cob (n : Nat) (φ : List Nat → R) : List Nat → R :=
  fun σ => sum (toSemi K) (fun i => K.mul (sg K i) (φ (del σ i))) (rng (n + 1))

theorem sum_ext_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) →
    sum (toSemi K) f (rng n) = sum (toSemi K) g (rng n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ (toSemi K) f n, sum_rng_succ (toSemi K) g n, sum_ext_lt f g n (fun i hi => h i (Nat.le.step hi)),
      h n Nat.le.refl]

theorem sum_shift (f : Nat → R) : ∀ n, sum (toSemi K) f (rng (n + 1))
    = K.add (f 0) (sum (toSemi K) (fun j => f (j + 1)) (rng n))
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ (toSemi K) f (n + 1), sum_shift f n, sum_rng_succ (toSemi K) (fun j => f (j + 1)) n]
    exact K.add_assoc _ _ _

/-- **the Leibniz rule**: δ(φ ∪_p ψ) = δφ ∪_(p+1) ψ + (−1)^p φ ∪_p δψ. -/
theorem leibniz (p q : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    cob K (p + 1 + q) (cup K p φ ψ) σ
      = K.add (cup K (p + 1) (cob K (p + 1) φ) ψ σ) (K.mul (sg K p) (cup K p φ (cob K (q + 1) ψ) σ)) := by
  have hL : cob K (p + 1 + q) (cup K p φ ψ) σ
      = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (K.mul (φ (del (σ.take (p + 2)) i)) (ψ (σ.drop (p + 1)))))
          (rng (p + 1)))
        (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.neg (sg K p)))
          (K.mul (φ (σ.take (p + 1))) (ψ (del (σ.drop p) (j + 1))))) (rng (q + 1))) := by
    show sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (φ ((del σ k).take (p + 1))) (ψ ((del σ k).drop p))))
      (rng ((p + 1) + (q + 1))) = _
    rw [sum_rng_add (toSemi K) _ (p + 1) (q + 1)]
    have h1 : sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (φ ((del σ k).take (p + 1))) (ψ ((del σ k).drop p))))
          (rng (p + 1))
        = sum (toSemi K) (fun i => K.mul (sg K i) (K.mul (φ (del (σ.take (p + 2)) i)) (ψ (σ.drop (p + 1)))))
          (rng (p + 1)) :=
      sum_ext_lt K _ _ (p + 1) (fun i hi => by rw [take_del p i σ hi, drop_del p i σ hi])
    have h2 : sum (toSemi K) (fun j => K.mul (sg K (p + 1 + j))
          (K.mul (φ ((del σ (p + 1 + j)).take (p + 1))) (ψ ((del σ (p + 1 + j)).drop p)))) (rng (q + 1))
        = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.neg (sg K p)))
          (K.mul (φ (σ.take (p + 1))) (ψ (del (σ.drop p) (j + 1))))) (rng (q + 1)) :=
      sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K (p + 1 + j)) (K.mul (φ ((del σ (p + 1 + j)).take (p + 1))) (ψ ((del σ (p + 1 + j)).drop p)))
          = K.mul (K.mul (sg K j) (K.neg (sg K p))) (K.mul (φ (σ.take (p + 1))) (ψ (del (σ.drop p) (j + 1))))
        rw [nadd_comm (p + 1) j, take_del_hi j p σ, drop_del_hi j p σ]
        exact congrArg (fun s => K.mul s _) (sg_add K j (p + 1))) (rng (q + 1))
    show K.add _ _ = _
    exact congr (congrArg K.add h1) h2
  have hR1 : cup K (p + 1) (cob K (p + 1) φ) ψ σ
      = K.mul (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (φ (del (σ.take (p + 2)) i))) (rng (p + 1)))
          (K.mul (K.neg (sg K p)) (φ (σ.take (p + 1))))) (ψ (σ.drop (p + 1))) := by
    show K.mul (sum (toSemi K) (fun i => K.mul (sg K i) (φ (del (σ.take (p + 2)) i))) (rng (p + 1 + 1)))
      (ψ (σ.drop (p + 1))) = _
    rw [sum_rng_succ]
    show K.mul (K.add _ (K.mul (sg K (p + 1)) (φ (del (σ.take (p + 1 + 1)) (p + 1))))) _ = _
    rw [del_take (p + 1) σ]
    rfl
  have hR2 : cup K p φ (cob K (q + 1) ψ) σ
      = K.mul (φ (σ.take (p + 1))) (K.add (ψ (σ.drop (p + 1)))
          (sum (toSemi K) (fun j => K.mul (K.neg (sg K j)) (ψ (del (σ.drop p) (j + 1)))) (rng (q + 1)))) := by
    show K.mul (φ (σ.take (p + 1))) (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (σ.drop p) i))) (rng (q + 1 + 1)))
      = _
    rw [sum_shift K _ (q + 1)]
    show K.mul _ (K.add (K.mul K.one (ψ (del (σ.drop p) 0))) _) = _
    rw [del_drop0, K.one_mul]
    rfl
  have hlow : sum (toSemi K) (fun i => K.mul (sg K i) (K.mul (φ (del (σ.take (p + 2)) i)) (ψ (σ.drop (p + 1)))))
        (rng (p + 1))
      = K.mul (sum (toSemi K) (fun i => K.mul (sg K i) (φ (del (σ.take (p + 2)) i))) (rng (p + 1)))
          (ψ (σ.drop (p + 1))) :=
    (sum_ext (toSemi K) _ (fun i => K.mul (K.mul (sg K i) (φ (del (σ.take (p + 2)) i))) (ψ (σ.drop (p + 1))))
      (fun i => (K.mul_assoc _ _ _).symm) (rng (p + 1))).trans
      (sum_mul (toSemi K) (ψ (σ.drop (p + 1))) (fun i => K.mul (sg K i) (φ (del (σ.take (p + 2)) i))) (rng (p + 1))).symm
  have hhigh : sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.neg (sg K p)))
        (K.mul (φ (σ.take (p + 1))) (ψ (del (σ.drop p) (j + 1))))) (rng (q + 1))
      = K.mul (K.mul (sg K p) (φ (σ.take (p + 1))))
          (sum (toSemi K) (fun j => K.mul (K.neg (sg K j)) (ψ (del (σ.drop p) (j + 1)))) (rng (q + 1))) :=
    (sum_ext (toSemi K) _ (fun j => K.mul (K.mul (sg K p) (φ (σ.take (p + 1))))
        (K.mul (K.neg (sg K j)) (ψ (del (σ.drop p) (j + 1)))))
      (fun j => by
        show K.mul (K.mul (sg K j) (K.neg (sg K p))) (K.mul (φ (σ.take (p + 1))) (ψ (del (σ.drop p) (j + 1))))
          = K.mul (K.mul (sg K p) (φ (σ.take (p + 1)))) (K.mul (K.neg (sg K j)) (ψ (del (σ.drop p) (j + 1))))
        lib_ring) (rng (q + 1))).trans
      (mul_sum (toSemi K) (K.mul (sg K p) (φ (σ.take (p + 1))))
        (fun j => K.mul (K.neg (sg K j)) (ψ (del (σ.drop p) (j + 1)))) (rng (q + 1))).symm
  rw [hL, hR1, hR2, hlow, hhigh]
  lib_ring

end SimpCob

#print axioms SimpCob.del
#print axioms SimpCob.nzero_add
#print axioms SimpCob.nadd_comm
#print axioms SimpCob.take_del
#print axioms SimpCob.drop_del
#print axioms SimpCob.take_del_hi
#print axioms SimpCob.drop_del_hi
#print axioms SimpCob.del_take
#print axioms SimpCob.del_drop0
#print axioms SimpCob.sg
#print axioms SimpCob.sg_add
#print axioms SimpCob.cob
#print axioms SimpCob.sum_ext_lt
#print axioms SimpCob.sum_shift
#print axioms SimpCob.leibniz
