/-
  ym/GaussSphere — T45, H0 step 9: the radial moments of ℝ⁴ and the sphere normalisation of the SU(2) moments.

  r² = Σ_{i<n} x_i² as a term list. For Q homogeneous of degree d in n variables,
    G(Q · r²) = (d + n) · G(Q)                 (each x_i² contributes α_i + 1, Σ_i α_i = d)
  hence on ℝ⁴
    norm_moment     G(|x|^{2k}) = 2^k (k+1)!
    haar_sphere     4^k · G(x₀^{2k}) = mom(2k) · G(|x|^{2k})
  i.e. the SU(2) Haar moments of tr U = 2x₀ (walk counts mom(2k) = C_k, SU2Haar) are the normalised averages
  G((2x₀)^{2k}) / G(|x|^{2k}) of the rotation- and SU(2)-bi-invariant functional G (GaussRot, GaussQuat).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussCatalan

namespace GaussSphere

open SU2Char SU2CharExp SU2Haar Gauss GaussPoly GaussSubst GaussRot

variable {R : Type} (K : DetChain.CRing R)

/-! ### Nat bookkeeping -/

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumN f m + f m

theorem sumN_shift (f : Nat → Nat) : ∀ m, sumN f (m + 1) = f 0 + sumN (fun i => f (i + 1)) m
  | 0 => by show 0 + f 0 = f 0; exact Nat.zero_add _
  | m + 1 => by
    show sumN f (m + 1) + f (m + 1) = f 0 + (sumN (fun i => f (i + 1)) m + f (m + 1))
    rw [sumN_shift f m]; lib_nat

theorem sum_nth : ∀ α : List Nat, sumN (fun i => nthE i α + 1) α.length = sumL α + α.length
  | [] => rfl
  | a :: α => by
    show sumN (fun i => nthE i (a :: α) + 1) (α.length + 1) = (a + sumL α) + (α.length + 1)
    rw [sumN_shift]
    show (a + 1) + sumN (fun i => nthE i α + 1) α.length = _
    rw [sum_nth α]; lib_nat

theorem nth_inc_self : ∀ (i : Nat) (α : List Nat), i < α.length → nthE i (incAt i α) = nthE i α + 1
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | i + 1, _ :: α, h => nth_inc_self i α (Nat.lt_of_succ_lt_succ h)

theorem dec_inc : ∀ (i : Nat) (α : List Nat), decAt i (incAt i α) = α
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, a :: α => by show a :: decAt i (incAt i α) = a :: α; rw [dec_inc i α]

theorem sum_incAt : ∀ (i : Nat) (α : List Nat), i < α.length → sumL (incAt i α) = sumL α + 1
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, a :: α, _ => by show (a + 1) + sumL α = (a + sumL α) + 1; lib_nat
  | i + 1, a :: α, h => by
    show a + sumL (incAt i α) = (a + sumL α) + 1
    rw [sum_incAt i α (Nat.lt_of_succ_lt_succ h)]; lib_nat

theorem sum_addE : ∀ α β : List Nat, sumL (addE α β) = sumL α + sumL β
  | [], β => (Nat.zero_add _).symm
  | a :: α, [] => rfl
  | a :: α, b :: β => by
    show (a + b) + sumL (addE α β) = (a + sumL α) + (b + sumL β)
    rw [sum_addE α β]; lib_nat

theorem sum_zeros : ∀ n, sumL (zerosL n) = 0
  | 0 => rfl
  | n + 1 => by show 0 + sumL (zerosL n) = 0; rw [sum_zeros n]

/-- G(x_i² x^α) = (α_i + 1) G(x^α) -/
theorem GM_sq (i : Nat) (α : List Nat) (h : i < α.length) : GM (incAt i (incAt i α)) = (nthE i α + 1) * GM α := by
  rw [G_ibp i (incAt i α) (by rw [len_incAt]; exact h), nth_inc_self i α h, dec_inc]

/-! ### r² and homogeneity -/

def sq (n i : Nat) : List Nat := incAt i (unitE n i)

def r2F (n : Nat) : Nat → List (Term R)
  | 0 => []
  | m + 1 => r2F n m ++ [(K.one, sq n m)]

def r2 (n : Nat) : List (Term R) := r2F K n n

theorem addE_sq (n m : Nat) (hm : m < n) (α : List Nat) (hl : α.length = n) : addE α (sq n m) = incAt m (incAt m α) := by
  have hz : (zerosL n).length = n := len_zeros n
  have h1 : m < (incAt m (zerosL n)).length := by rw [len_incAt, hz]; exact hm
  show addE α (incAt m (incAt m (zerosL n))) = _
  rw [← inc_addE m α _ h1 (by rw [len_incAt, hz, hl]), ← inc_addE m α _ (by rw [hz]; exact hm) (by rw [hz, hl]), ← hl,
    addE_zeros]

def HomP (n d : Nat) : List (Term R) → Prop
  | [] => True
  | t :: p => t.2.length = n ∧ sumL t.2 = d ∧ HomP n d p

theorem hom_app (n d : Nat) : ∀ p q : List (Term R), HomP n d p → HomP n d q → HomP n d (p ++ q)
  | [], _, _, hq => hq
  | _ :: p, q, hp, hq => ⟨hp.1, hp.2.1, hom_app n d p q hp.2.2 hq⟩

theorem hom_map (n d e : Nat) (t : Term R) (ht : t.2.length = n) (hs : sumL t.2 = d) :
    ∀ B : List (Term R), HomP n e B → HomP n (d + e) (B.map (mulT K t))
  | [], _ => trivial
  | s :: B, h => ⟨(len_addE t.2 s.2 (ht.trans h.1.symm)).trans ht, by show sumL (addE t.2 s.2) = _; rw [sum_addE, hs, h.2.1],
      hom_map n d e t ht hs B h.2.2⟩

theorem hom_mulP (n d e : Nat) (B : List (Term R)) (hB : HomP n e B) :
    ∀ A : List (Term R), HomP n d A → HomP n (d + e) (mulP K A B)
  | [], _ => trivial
  | t :: A, h => hom_app n _ _ _ (hom_map K n d e t h.1 h.2.1 B hB) (hom_mulP n d e B hB A h.2.2)

theorem hom_r2F (n : Nat) : ∀ m, m ≤ n → HomP n 2 (r2F K n m)
  | 0, _ => trivial
  | m + 1, hm => by
    have hz : (zerosL n).length = n := len_zeros n
    have hu : (unitE n m).length = n := (len_incAt m _).trans hz
    refine hom_app n 2 _ _ (hom_r2F n m (Nat.le_of_succ_le hm)) ⟨(len_incAt m _).trans hu, ?_, trivial⟩
    show sumL (incAt m (incAt m (zerosL n))) = 2
    rw [sum_incAt m _ (by rw [len_incAt, hz]; exact hm), sum_incAt m _ (by rw [hz]; exact hm), sum_zeros]

theorem hom_pow (n : Nat) : ∀ k, HomP n (2 * k) (powP K n (r2 K n) k)
  | 0 => ⟨len_zeros n, sum_zeros n, trivial⟩
  | k + 1 => by
    have := hom_mulP K n (2 * k) 2 (r2 K n) (hom_r2F K n n (Nat.le_refl n)) _ (hom_pow n k)
    rw [show 2 * k + 2 = 2 * (k + 1) by lib_nat] at this
    exact this

/-! ### the radial recursion -/

theorem sumK_cN (f : Nat → Nat) : ∀ m, sumK K (fun i => cN K (f i)) m = cN K (sumN f m)
  | 0 => rfl
  | m + 1 => by
    show K.add (sumK K (fun i => cN K (f i)) m) (cN K (f m)) = cN K (sumN f m + f m)
    rw [sumK_cN f m, cN_add]

theorem row_r2F (n : Nat) (t : Term R) (ht : t.2.length = n) : ∀ m, m ≤ n →
    row K t (r2F K n m) = K.mul (sumK K (fun i => cN K (nthE i t.2 + 1)) m) (K.mul t.1 (cN K (GM t.2)))
  | 0, _ => by show K.zero = K.mul K.zero _; rw [K.mul_comm, DetChain.mul_zero]
  | m + 1, hm => by
    rw [show r2F K n (m + 1) = r2F K n m ++ [(K.one, sq n m)] from rfl, row_app, row_r2F n t ht m (Nat.le_of_succ_le hm)]
    show K.add _ (K.add (K.mul (K.mul t.1 K.one) (cN K (GM (addE t.2 (sq n m))))) K.zero)
      = K.mul (K.add (sumK K (fun i => cN K (nthE i t.2 + 1)) m) (cN K (nthE m t.2 + 1))) _
    rw [addE_sq n m hm t.2 ht, GM_sq m t.2 (by rw [ht]; exact hm), cN_mul]
    generalize sumK K (fun i => cN K (nthE i t.2 + 1)) m = s
    generalize cN K (nthE m t.2 + 1) = a
    generalize cN K (GM t.2) = g
    lib_ring

theorem Gp_mul_r2 (n d : Nat) : ∀ Q : List (Term R), HomP n d Q → Gp K (mulP K Q (r2 K n)) = K.mul (cN K (d + n)) (Gp K Q)
  | [], _ => by show K.zero = K.mul _ K.zero; rw [DetChain.mul_zero]
  | t :: Q, h => by
    rw [Gp_mulP]
    show K.add (row K t (r2 K n)) (Bf K Q (r2 K n)) = K.mul (cN K (d + n)) (K.add (K.mul t.1 (cN K (GM t.2))) (Gp K Q))
    rw [← Gp_mulP, Gp_mul_r2 n d Q h.2.2]
    show K.add (row K t (r2F K n n)) _ = _
    rw [row_r2F K n t h.1 n (Nat.le_refl n), sumK_cN, ← h.1, sum_nth, h.2.1, h.1]
    generalize cN K (d + n) = c
    generalize Gp K Q = q
    generalize K.mul t.1 (cN K (GM t.2)) = g
    lib_ring

/-- **Radial moments of ℝ⁴:** G(|x|^{2k}) = 2^k (k+1)!. -/
theorem norm_moment : ∀ k, Gp K (powP K 4 (r2 K 4) k) = cN K (2 ^ k * fact (k + 1))
  | 0 => by
    show K.add (K.mul K.one (cN K (GM (zerosL 4)))) K.zero = cN K 1
    rw [GM_zeros, cN_one, K.one_mul, DetChain.add_zero']
  | k + 1 => by
    show Gp K (mulP K (powP K 4 (r2 K 4) k) (r2 K 4)) = _
    rw [Gp_mul_r2 K 4 (2 * k) _ (hom_pow K 4 k), norm_moment k, ← cN_mul]
    congr 1
    show (2 * k + 4) * (2 ^ k * fact (k + 1)) = 2 ^ k * 2 * (fact (k + 1) * (k + 1 + 1))
    generalize 2 ^ k = p
    generalize fact (k + 1) = f
    lib_nat

theorem pow4 : ∀ k : Nat, 4 ^ k = 2 ^ k * 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show 4 ^ k * 4 = 2 ^ k * 2 * (2 ^ k * 2)
    rw [pow4 k]; generalize 2 ^ k = p; lib_nat

/-- **The SU(2) Haar moments are the normalised Gaussian averages on ℝ⁴:**
    4^k · G(x₀^{2k}) = mom(2k) · G(|x|^{2k}),   i.e.  ∫ (tr U)^{2k} dU = G((2x₀)^{2k}) / G(|x|^{2k}). -/
theorem haar_sphere (k : Nat) :
    K.mul (cN K (4 ^ k)) (Gp K [(K.one, [2 * k, 0, 0, 0])]) = K.mul (cN K (mom (2 * k))) (Gp K (powP K 4 (r2 K 4) k)) := by
  rw [norm_moment, ← cN_mul]
  show K.mul (cN K (4 ^ k)) (K.add (K.mul K.one (cN K (gm (2 * k) * (1 * (1 * (1 * 1)))))) K.zero) = _
  rw [K.one_mul, DetChain.add_zero', ← cN_mul]
  congr 1
  rw [pow4]
  have c := GaussCatalan.catalan_gauss k
  generalize 2 ^ k = p at c ⊢
  generalize gm (2 * k) = g at c ⊢
  generalize mom (2 * k) = M at c ⊢
  generalize fact (k + 1) = f at c ⊢
  calc p * p * (g * (1 * (1 * (1 * 1)))) = p * (p * g) := by lib_nat
    _ = p * (M * f) := by rw [c]
    _ = M * (p * f) := by lib_nat

end GaussSphere

#print axioms GaussSphere.norm_moment
#print axioms GaussSphere.haar_sphere
