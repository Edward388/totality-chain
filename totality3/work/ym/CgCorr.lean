/-
  ym/CgCorr — T45, G78m route (f), part 6c(ii): the second sum of CgSplit.cgc_split by distance.
    dotD a b D = Σ_j a_j b_{j+D},   R_0 = dotD a b 0,  R_{D+1} = dotD a b (D+1) + dotD b a (D+1)  (= Σ_{|j−k|=D} a_j b_k)
    corr_sum   Σ_j Σ_k a_j b_k g(|j−k|) = Σ_{D<B} R_D g(D)     (B ≥ |a|, |b|)
  Proof by HeatPair.corrS_cons (peeling first entries).
  Lean 4 core only, no axioms.
-/
import ym.CgSum

namespace CgCorr

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSum

variable {R : Type} (K : DetChain.CRing R)

def dotD (a b : List R) (D : Nat) : R := dot K 0 a (fun j => co K b (j + D))

def Rd (a b : List R) : Nat → R
  | 0 => dotD K a b 0
  | D + 1 => K.add (dotD K a b (D + 1)) (dotD K b a (D + 1))

/-- contribution of the first entries x, y at distance D -/
def pk (x y : R) (a b : List R) : Nat → R
  | 0 => K.mul x y
  | D + 1 => K.add (K.mul x (co K b D)) (K.mul y (co K a D))

theorem dot_zero_fn : ∀ (a : List R) (m : Nat), dot K m a (fun _ => K.zero) = K.zero
  | [], _ => rfl
  | x :: a, m => by
    show K.add (K.mul x K.zero) (dot K (m + 1) a (fun _ => K.zero)) = K.zero
    rw [dot_zero_fn a (m + 1)]
    lib_ring

theorem dotD_nil (a : List R) (D : Nat) : dotD K a [] D = K.zero := dot_zero_fn K a 0

theorem dotD_cons (x y : R) (a b : List R) (D : Nat) :
    dotD K (x :: a) (y :: b) D = K.add (K.mul x (co K (y :: b) D)) (dotD K a b D) := by
  show K.add (K.mul x (co K (y :: b) (0 + D))) (dot K 1 a (fun j => co K (y :: b) (j + D))) = _
  rw [Nat.zero_add, Fusion.dot_succ]
  congr 1
  exact SU2Char.dot_ext K _ _ (fun j => by
    show co K (y :: b) (j + 1 + D) = co K b (j + D)
    rw [show j + 1 + D = (j + D) + 1 by lib_nat]
    rfl) 0 a

theorem Rd_nil_l (b : List R) : ∀ D, Rd K [] b D = K.zero
  | 0 => rfl
  | D + 1 => by
    show K.add K.zero (dotD K b [] (D + 1)) = K.zero
    rw [dotD_nil]
    lib_ring

theorem Rd_nil_r (a : List R) : ∀ D, Rd K a [] D = K.zero
  | 0 => dotD_nil K a 0
  | D + 1 => by
    show K.add (dotD K a [] (D + 1)) K.zero = K.zero
    rw [dotD_nil]
    lib_ring

theorem corrS_nil_r (a : List R) (g : Nat → R) : corrS K a [] g = K.zero := dot_zero_fn K a 0

theorem sumN_zero_fn (f : Nat → R) (h : ∀ D, f D = K.zero) (n : Nat) : QBinom.sumN K f n = K.zero := by
  rw [QBinom.sumN_ext K f (fun _ => K.zero) h n, sumN_zero]

/-- **peeling** R(x::a, y::b) = R(a, b) + pk -/
theorem Rd_cons (x y : R) (a b : List R) : ∀ D, Rd K (x :: a) (y :: b) D = K.add (Rd K a b D) (pk K x y a b D)
  | 0 => by
    show dotD K (x :: a) (y :: b) 0 = K.add (dotD K a b 0) (K.mul x y)
    rw [dotD_cons]
    show K.add (K.mul x y) (dotD K a b 0) = _
    exact K.add_comm _ _
  | D + 1 => by
    show K.add (dotD K (x :: a) (y :: b) (D + 1)) (dotD K (y :: b) (x :: a) (D + 1))
      = K.add (K.add (dotD K a b (D + 1)) (dotD K b a (D + 1))) (K.add (K.mul x (co K b D)) (K.mul y (co K a D)))
    rw [dotD_cons, dotD_cons]
    show K.add (K.add (K.mul x (co K b D)) (dotD K a b (D + 1))) (K.add (K.mul y (co K a D)) (dotD K b a (D + 1))) = _
    generalize co K b D = u; generalize co K a D = v
    generalize dotD K a b (D + 1) = s; generalize dotD K b a (D + 1) = t
    lib_ring

/-- a list-weighted sum extends to any bound past the list -/
theorem dot_ext_B (L : List R) (h : Nat → R) (B : Nat) (hB : L.length ≤ B) :
    dot K 1 L h = QBinom.sumN K (fun i => K.mul (co K L i) (h (1 + i))) B := by
  rw [dot_sum]
  match le_ex _ _ hB with
  | ⟨k, hk⟩ =>
    rw [hk]
    exact (sumN_stab K (fun i => K.mul (co K L i) (h (1 + i))) _ (fun T hT => by
      show K.mul (co K L T) (h (1 + T)) = K.zero
      rw [co_ge' K _ T hT]; lib_ring) k).symm

/-- **the |j−k| part by distance** -/
theorem corr_sum (g : Nat → R) : ∀ (a b : List R) (B : Nat), a.length ≤ B → b.length ≤ B →
    corrS K a b g = QBinom.sumN K (fun D => K.mul (Rd K a b D) (g D)) B
  | [], b, B, _, _ => by
    rw [sumN_zero_fn K _ (fun D => by show K.mul (Rd K [] b D) (g D) = K.zero; rw [Rd_nil_l]; lib_ring)]
    rfl
  | _ :: a, [], B, _, _ => by
    rw [corrS_nil_r, sumN_zero_fn K _ (fun D => by show K.mul (Rd K _ [] D) (g D) = K.zero; rw [Rd_nil_r]; lib_ring)]
  | _ :: _, _ :: _, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | x :: a, y :: b, B + 1, ha, hb => by
    have ha' : a.length ≤ B := Nat.le_of_succ_le_succ ha
    have hb' : b.length ≤ B := Nat.le_of_succ_le_succ hb
    rw [corrS_cons, corr_sum g a b (B + 1) (Nat.le_succ_of_le ha') (Nat.le_succ_of_le hb'),
      QBinom.sumN_ext K (fun D => K.mul (Rd K (x :: a) (y :: b) D) (g D))
        (fun D => K.add (K.mul (Rd K a b D) (g D)) (K.mul (pk K x y a b D) (g D)))
        (fun D => by rw [Rd_cons]; generalize Rd K a b D = r; generalize pk K x y a b D = p; lib_ring) (B + 1),
      QBinom.sumN_add, sumN_front K (fun D => K.mul (pk K x y a b D) (g D)),
      dot_ext_B K b g B hb', dot_ext_B K a g B ha']
    show _ = K.add _ (K.add (K.mul (K.mul x y) (g 0))
      (QBinom.sumN K (fun i => K.mul (K.add (K.mul x (co K b i)) (K.mul y (co K a i))) (g (i + 1))) B))
    rw [QBinom.sumN_ext K (fun i => K.mul (K.add (K.mul x (co K b i)) (K.mul y (co K a i))) (g (i + 1)))
        (fun i => K.add (K.mul x (K.mul (co K b i) (g (1 + i)))) (K.mul y (K.mul (co K a i) (g (1 + i)))))
        (fun i => by
          rw [show i + 1 = 1 + i by lib_nat]
          generalize co K b i = u; generalize co K a i = v; generalize g (1 + i) = w; lib_ring) B,
      QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul]
    generalize QBinom.sumN K (fun i => K.mul (co K b i) (g (1 + i))) B = P
    generalize QBinom.sumN K (fun i => K.mul (co K a i) (g (1 + i))) B = P'
    generalize QBinom.sumN K (fun D => K.mul (Rd K a b D) (g D)) (B + 1) = C
    lib_ring

end CgCorr

#print axioms CgCorr.dotD_cons
#print axioms CgCorr.Rd_cons
#print axioms CgCorr.dot_ext_B
#print axioms CgCorr.corr_sum
