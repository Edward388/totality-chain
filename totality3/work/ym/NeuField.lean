/-
  ym/NeuField — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l8b): the field h Σ_(j < N) (1 − h T)^j g for a symmetric linear operator T.
  For the gradient g of the action and T the covariant second derivative at a fixed configuration this is a polynomial in the links, so ym/FieldId applies to it; T is not built here.
    tele     **T X_N = g − (1 − h T)^N g**
    gen      when g = T a + ρ:  X_N · g = a · g − a · (1 − h T)^N g + X_N · ρ
    free     so for ρ = 0, the free action a · T a / 2, twice the action minus X_N · g is a · (1 − h T)^N g
    pos      X_N · g ≥ 0 when h ≥ 0 and 1 − h T ≥ 0
    rem      in the free case the remainder is ≥ 0 for even N, when T ≥ 0
  For SU(2) the vector ρ is the cubic part; no bound of X_N · ρ is proved.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CubeMono
import ym.SphPos

namespace NeuField

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono

variable {A : Type} (L : List A)

/-- the scalar product -/
def ip (x y : A → Q) : Q := I ratR x L y

theorem ip_cg (x x' y y' : A → Q) (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) : ip L x y = ip L x' y' := sm_cg ratR _ _ (fun i => by rw [hx, hy]) L
theorem ip_sy (x y : A → Q) : ip L x y = ip L y x := sm_cg ratR _ _ (fun _ => ratR.mul_comm _ _) L
theorem ip_ad (x y z : A → Q) : ip L x (fun i => ratR.add (y i) (z i)) = ratR.add (ip L x y) (ip L x z) := I_ad ratR x L y z
theorem ip_c (x y : A → Q) (c : Q) : ip L x (fun i => ratR.mul c (y i)) = ratR.mul c (ip L x y) := I_c ratR x L c y

theorem ip_nn (x : A → Q) : ∀ L : List A, ratO.le ratR.zero (ip L x x)
  | [] => ratO.le_refl _
  | i :: L => nn_add ratR ratO _ _ (SphPos.sq0 (x i)) (ip_nn x L)

/-- symmetric linear operators -/
structure Op (T : (A → Q) → A → Q) : Prop where
  cg : ∀ x y, (∀ i, x i = y i) → ∀ i, T x i = T y i
  ad : ∀ x y i, T (fun j => ratR.add (x j) (y j)) i = ratR.add (T x i) (T y i)
  sc : ∀ (c : Q) x i, T (fun j => ratR.mul c (x j)) i = ratR.mul c (T x i)
  sa : ∀ x y, ip L (T x) y = ip L x (T y)

section
variable (T : (A → Q) → A → Q) (H : Op L T) (h : Q)

/-- 1 − h T -/
def S1 (x : A → Q) (i : A) : Q := ratR.add (x i) (ratR.mul (ratR.neg h) (T x i))
/-- its powers -/
def pw (x : A → Q) : Nat → A → Q
  | 0 => x
  | n + 1 => S1 T h (pw x n)
/-- **the field** -/
def Xn (g : A → Q) : Nat → A → Q
  | 0 => fun _ => ratR.zero
  | n + 1 => fun i => ratR.add (Xn g n i) (ratR.mul h (pw T h g n i))

include H in
theorem T0 (i : A) : T (fun _ => ratR.zero) i = ratR.zero := by
  have a := H.sc ratR.zero (fun _ => ratR.zero) i
  have b := H.cg (fun _ => ratR.zero) (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => by lib_ring) i
  rw [b, a]
  generalize T (fun _ => ratR.zero) i = x
  lib_ring

include H in
/-- **the telescoping sum** -/
theorem tele (g : A → Q) : ∀ n i, T (Xn T h g n) i = ratR.add (g i) (ratR.neg (pw T h g n i))
  | 0, i => by
    show T (fun _ => ratR.zero) i = ratR.add (g i) (ratR.neg (g i))
    rw [T0 L T H]
    exact (ratR.add_neg _).symm
  | n + 1, i => by
    show T (fun j => ratR.add (Xn T h g n j) (ratR.mul h (pw T h g n j))) i = ratR.add (g i) (ratR.neg (ratR.add (pw T h g n i) (ratR.mul (ratR.neg h) (T (pw T h g n) i))))
    rw [H.ad, H.sc, tele g n i]
    generalize T (pw T h g n) i = x
    generalize pw T h g n i = y
    lib_ring

include H in
/-- **the field against the gradient** -/
theorem gen (g a ρ : A → Q) (hg : ∀ i, g i = ratR.add (T a i) (ρ i)) (n : Nat) :
    ip L (Xn T h g n) g = ratR.add (ratR.add (ip L a g) (ratR.neg (ip L a (pw T h g n)))) (ip L (Xn T h g n) ρ) := by
  rw [ip_cg L (Xn T h g n) (Xn T h g n) g (fun i => ratR.add (T a i) (ρ i)) (fun _ => rfl) hg, ip_ad, ← H.sa, ip_sy L (T (Xn T h g n)) a,
    ip_cg L a a (T (Xn T h g n)) (fun i => ratR.add (g i) (ratR.mul (ratR.neg ratR.one) (pw T h g n i))) (fun _ => rfl) (fun i => by
      rw [tele L T H h g n i]
      generalize pw T h g n i = y
      lib_ring), ip_ad, ip_c]
  generalize ip L a (pw T h g n) = x
  generalize ip L a g = y
  generalize ip L (Xn T h g n) ρ = z
  lib_ring

include H in
/-- **the free case** -/
theorem free (g a : A → Q) (hg : ∀ i, g i = T a i) (n : Nat) : ratR.add (ip L a g) (ratR.neg (ip L (Xn T h g n) g)) = ip L a (pw T h g n) := by
  have k := gen L T H h g a (fun _ => ratR.zero) (fun i => by
    rw [hg i]
    generalize T a i = x
    lib_ring) n
  have z : ip L (Xn T h g n) (fun _ => ratR.zero) = ratR.zero := by
    have e := ip_c L (Xn T h g n) (fun _ => ratR.zero) ratR.zero
    rw [ip_cg L _ (Xn T h g n) (fun _ => ratR.zero) (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => rfl) (fun _ => by lib_ring), e]
    generalize ip L (Xn T h g n) (fun _ => ratR.zero) = x
    lib_ring
  rw [k, z]
  generalize ip L a (pw T h g n) = x
  generalize ip L a g = y
  lib_ring

include H in
theorem s1_sa (x y : A → Q) : ip L (S1 T h x) y = ip L x (S1 T h y) := by
  rw [ip_sy L (S1 T h x) y]
  show ip L y (fun i => ratR.add (x i) (ratR.mul (ratR.neg h) (T x i))) = ip L x (fun i => ratR.add (y i) (ratR.mul (ratR.neg h) (T y i)))
  rw [ip_ad, ip_ad, ip_c, ip_c, ip_sy L y x, ip_sy L y (T x), H.sa]

include H in
theorem shift (g : A → Q) (n : Nat) : ∀ m k, ip L (pw T h g (m + n)) (pw T h g k) = ip L (pw T h g n) (pw T h g (m + k))
  | 0, k => by rw [Nat.zero_add, Nat.zero_add]
  | m + 1, k => by
    rw [Nat.succ_add, Nat.succ_add]
    show ip L (S1 T h (pw T h g (m + n))) (pw T h g k) = _
    rw [s1_sa L T H h]
    exact (shift g n m (k + 1)).trans (by rw [Nat.add_succ])

/-- every number is n + n or n + n + 1 -/
theorem par : ∀ k : Nat, ∃ n, k = n + n ∨ k = n + n + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 => by
    obtain ⟨n, e | e⟩ := par k
    · exact ⟨n, Or.inr (congrArg Nat.succ e)⟩
    · exact ⟨n + 1, Or.inl (by rw [e]; lib_nat)⟩

variable (P : ∀ x, ratO.le ratR.zero (ip L x (S1 T h x)))

include H P in
theorem pw_nn (g : A → Q) (k : Nat) : ratO.le ratR.zero (ip L (pw T h g k) g) := by
  obtain ⟨n, e | e⟩ := par k
  · rw [e]
    have a : ip L (pw T h g (n + n)) g = ip L (pw T h g n) (pw T h g n) := shift L T H h g n n 0
    rw [a]
    exact ip_nn (pw T h g n) L
  · have a : ip L (pw T h g ((n + 1) + n)) g = ip L (pw T h g n) (pw T h g (n + 1)) := shift L T H h g n (n + 1) 0
    rw [e, show n + n + 1 = (n + 1) + n by lib_nat, a]
    exact P (pw T h g n)

include H P in
/-- **the field has a component ≥ 0 along the gradient** -/
theorem pos (h0 : ratO.le ratR.zero h) (g : A → Q) : ∀ n, ratO.le ratR.zero (ip L (Xn T h g n) g)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    rw [ip_sy]
    show ratR.zero = ip L g (fun _ => ratR.zero)
    have e := ip_c L g (fun _ => ratR.zero) ratR.zero
    rw [ip_cg L _ g (fun _ => ratR.zero) (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => rfl) (fun _ => by lib_ring), e]
    generalize ip L g (fun _ => ratR.zero) = x
    lib_ring)
  | n + 1 => by
    have e : ip L (Xn T h g (n + 1)) g = ratR.add (ip L (Xn T h g n) g) (ratR.mul h (ip L (pw T h g n) g)) := by
      rw [ip_sy L (Xn T h g (n + 1)) g]
      show ip L g (fun i => ratR.add (Xn T h g n i) (ratR.mul h (pw T h g n i))) = _
      rw [ip_ad, ip_c, ip_sy L g, ip_sy L g]
    rw [e]
    exact nn_add ratR ratO _ _ (pos h0 g n) (ratO.mul_nonneg _ _ h0 (pw_nn L T H h P g n))

include H in
theorem pw_T (a : A → Q) : ∀ n i, pw T h (T a) n i = T (pw T h a n) i
  | 0, _ => rfl
  | n + 1, i => by
    show ratR.add (pw T h (T a) n i) (ratR.mul (ratR.neg h) (T (pw T h (T a) n) i)) = T (fun j => ratR.add (pw T h a n j) (ratR.mul (ratR.neg h) (T (pw T h a n) j))) i
    rw [H.ad, H.sc, pw_T a n i, H.cg _ _ (pw_T a n) i]

include H in
/-- **the remainder of the free case is ≥ 0** -/
theorem rem (p : ∀ x, ratO.le ratR.zero (ip L x (T x))) (a : A → Q) (n : Nat) : ratO.le ratR.zero (ip L a (pw T h (T a) (n + n))) := by
  have s : ∀ m k, ip L (pw T h a k) (pw T h (T a) (m + n)) = ip L (pw T h a (m + k)) (pw T h (T a) n) := fun m => by
    induction m with
    | zero => intro k; rw [Nat.zero_add, Nat.zero_add]
    | succ m ih =>
      intro k
      rw [Nat.succ_add, Nat.succ_add]
      show ip L (pw T h a k) (S1 T h (pw T h (T a) (m + n))) = _
      rw [← s1_sa L T H h]
      exact (ih (k + 1)).trans (by rw [Nat.add_succ])
  have a1 : ip L a (pw T h (T a) (n + n)) = ip L (pw T h a n) (pw T h (T a) n) := s n 0
  rw [a1, ip_cg L _ _ _ _ (fun _ => rfl) (pw_T L T H h a n)]
  exact p _
end

end NeuField
#print axioms NeuField.ip_cg
#print axioms NeuField.ip_sy
#print axioms NeuField.ip_ad
#print axioms NeuField.ip_c
#print axioms NeuField.ip_nn
#print axioms NeuField.T0
#print axioms NeuField.tele
#print axioms NeuField.gen
#print axioms NeuField.free
#print axioms NeuField.s1_sa
#print axioms NeuField.shift
#print axioms NeuField.par
#print axioms NeuField.pw_nn
#print axioms NeuField.pos
#print axioms NeuField.pw_T
#print axioms NeuField.rem
