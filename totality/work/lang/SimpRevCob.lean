/-
  lang/SimpRevCob — SC_MAP step S4b, toward graded commutativity: the signed reversal
      (ρ̃_n φ)(σ) = ε_n φ(reverse σ),        ε_0 = 1,  ε_(n+1) = (−1)^(n+1) ε_n     (ε_n = (−1)^(n(n+1)/2))
  is a cochain map: δ(ρ̃_n φ) = ρ̃_(n+1)(δφ) on simplices of n + 2 vertices.
    del_mid, del_rev     deleting the vertex between A and B; del (rev σ) j = rev (del σ i) when i + j + 1 = |σ|
    sg_sq                (−1)^j (−1)^j = 1
    pair_sum             Σ_(i≤n) f i = Σ_(j≤n) g j when f i = g j for i + j = n (sum in reverse order)
    eps, rhoE, cob_rho   the signed reversal is a cochain map
  Lean 4 core plus lang/SimpRev; proofs by hand (lib_ring), no axioms.
-/
import lang.SimpRev

namespace SimpRevCob

open DetChain LibRing LibSum SimpCup SimpCob SimpRev

theorem del_mid {α : Type} (x : α) (B : List α) : ∀ A : List α, del (A ++ x :: B) A.length = A ++ B
  | [] => rfl
  | a :: A => congrArg (List.cons a) (del_mid x B A)

/-- **faces of the reversed simplex**. -/
theorem del_rev {α : Type} (σ : List α) (i j : Nat) (h : σ.length = i + j + 1) : del (rev σ) j = rev (del σ i) :=
  match split_len j σ i h with
  | ⟨A, x, B, hs, hA, hB⟩ => by
    subst hs hA hB
    have hr : rev (A ++ x :: B) = rev B ++ x :: rev A := by
      rw [rev_app]
      show (rev B ++ [x]) ++ rev A = rev B ++ x :: rev A
      rw [app_assoc']
      rfl
    rw [del_mid, hr, ← len_rev B, del_mid, rev_app]

variable {R : Type} (K : CRing R)

theorem sg_sq : ∀ j : Nat, K.mul (sg K j) (sg K j) = K.one
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | j + 1 => by
    show K.mul (K.neg (sg K j)) (K.neg (sg K j)) = K.one
    rw [← sg_sq j]
    lib_ring

/-- **a sum in reverse order**. -/
theorem pair_sum (f g : Nat → R) : ∀ n : Nat, (∀ i j, i + j = n → f i = g j) →
    sum (toSemi K) f (rng (n + 1)) = sum (toSemi K) g (rng (n + 1))
  | 0, h => sum_ext_lt K f g 1 (fun i hi =>
      match i, hi with
      | 0, _ => h 0 0 rfl
      | i + 1, hi => absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i))
  | n + 1, h => by
    rw [sum_shift K f (n + 1), sum_rng_succ (toSemi K) g (n + 1),
      pair_sum (fun i => f (i + 1)) g n (fun i j hij => h (i + 1) j ((Nat.succ_add i j).trans (congrArg Nat.succ hij))),
      h 0 (n + 1) (nzero_add (n + 1))]
    exact K.add_comm _ _

/-- ε_n = (−1)^(n(n+1)/2). -/
def eps : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (sg K (n + 1)) (eps n)

/-- the signed reversal of an n-cochain. -/
def rhoE (n : Nat) (φ : List Nat → R) : List Nat → R := fun σ => K.mul (eps K n) (φ (rev σ))

/-- **the signed reversal is a cochain map**. -/
theorem cob_rho (n : Nat) (φ : List Nat → R) (σ : List Nat) (h : σ.length = n + 2) :
    cob K (n + 1) (rhoE K n φ) σ = rhoE K (n + 1) (cob K (n + 1) φ) σ := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (K.mul (eps K n) (φ (rev (del σ i))))) (rng (n + 2))
    = K.mul (eps K (n + 1)) (sum (toSemi K) (fun j => K.mul (sg K j) (φ (del (rev σ) j))) (rng (n + 2)))
  refine (pair_sum K _ (fun j => K.mul (eps K (n + 1)) (K.mul (sg K j) (φ (del (rev σ) j)))) (n + 1) ?_).trans
    (mul_sum (toSemi K) _ _ _).symm
  exact (fun i j hij => by
    show K.mul (sg K i) (K.mul (eps K n) (φ (rev (del σ i))))
      = K.mul (eps K (n + 1)) (K.mul (sg K j) (φ (del (rev σ) j)))
    have e : eps K (n + 1) = K.mul (sg K i) (K.mul (sg K j) (eps K n)) := by
      show K.mul (sg K (n + 1)) (eps K n) = _
      rw [← hij, sg_add]
      lib_ring
    rw [del_rev σ i j (h.trans (congrArg Nat.succ hij.symm)), e]
    calc K.mul (sg K i) (K.mul (eps K n) (φ (rev (del σ i))))
        = K.mul (K.mul (sg K i) (K.mul (eps K n) (φ (rev (del σ i))))) (K.mul (sg K j) (sg K j)) := by
          rw [sg_sq]
          lib_ring
      _ = _ := by lib_ring)

end SimpRevCob

#print axioms SimpRevCob.del_mid
#print axioms SimpRevCob.del_rev
#print axioms SimpRevCob.sg_sq
#print axioms SimpRevCob.pair_sum
#print axioms SimpRevCob.cob_rho
