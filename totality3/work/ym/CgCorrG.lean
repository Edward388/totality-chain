/-
  ym/CgCorrG — T45, G78m route (f), part 6c(iv-a): a double list sum Σ_j Σ_k a_j b_k Φ(j,k) by distance, for any pair
  weight Φ (the pair (j, j+D) and its mirror (j+D, j)):
    dotG a b Φ D = Σ_i a_i b_{i+D} Φ(i, i+D),   RdG_0 = dotG a b Φ 0,  RdG_{D+1} = dotG a b Φ (D+1) + dotG b a Φᵀ (D+1)
    corr_sumG   Σ_j Σ_k a_j b_k Φ(j,k) = Σ_{D<B} RdG_D     (B ≥ |a|, |b|)
  Lean 4 core only, no axioms.
-/
import ym.CgCorr

namespace CgCorrG

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSum CgCorr

variable {R : Type} (K : DetChain.CRing R)

def sh (Φ : Nat → Nat → R) : Nat → Nat → R := fun j k => Φ (j + 1) (k + 1)
def tr (Φ : Nat → Nat → R) : Nat → Nat → R := fun j k => Φ k j

def corrG (a b : List R) (Φ : Nat → Nat → R) : R := dot K 0 a (fun j => dot K 0 b (fun k => Φ j k))

def dotG (a b : List R) (Φ : Nat → Nat → R) (D : Nat) : R := dot K 0 a (fun i => K.mul (co K b (i + D)) (Φ i (i + D)))

def RdG (a b : List R) (Φ : Nat → Nat → R) : Nat → R
  | 0 => dotG K a b Φ 0
  | D + 1 => K.add (dotG K a b Φ (D + 1)) (dotG K b a (tr Φ) (D + 1))

def pkG (x y : R) (a b : List R) (Φ : Nat → Nat → R) : Nat → R
  | 0 => K.mul x (K.mul y (Φ 0 0))
  | D + 1 => K.add (K.mul x (K.mul (co K b D) (Φ 0 (D + 1)))) (K.mul y (K.mul (co K a D) (Φ (D + 1) 0)))

theorem dotG_nil_r (a : List R) (Φ : Nat → Nat → R) (D : Nat) : dotG K a [] Φ D = K.zero := by
  show dot K 0 a (fun i => K.mul (co K [] (i + D)) (Φ i (i + D))) = K.zero
  rw [dot_ext K _ (fun _ => K.zero) (fun i => by show K.mul K.zero (Φ i (i + D)) = K.zero; lib_ring) 0 a]
  exact dot_zero_fn K a 0

theorem dotG_cons (x y : R) (a b : List R) (Φ : Nat → Nat → R) (D : Nat) :
    dotG K (x :: a) (y :: b) Φ D = K.add (K.mul x (K.mul (co K (y :: b) D) (Φ 0 D))) (dotG K a b (sh Φ) D) := by
  show K.add (K.mul x (K.mul (co K (y :: b) (0 + D)) (Φ 0 (0 + D))))
    (dot K 1 a (fun i => K.mul (co K (y :: b) (i + D)) (Φ i (i + D)))) = _
  rw [Nat.zero_add, Fusion.dot_succ]
  congr 1
  exact SU2Char.dot_ext K _ _ (fun i => by
    show K.mul (co K (y :: b) (i + 1 + D)) (Φ (i + 1) (i + 1 + D)) = K.mul (co K b (i + D)) (Φ (i + 1) (i + D + 1))
    rw [show i + 1 + D = (i + D) + 1 by lib_nat]
    rfl) 0 a

theorem RdG_nil_l (b : List R) (Φ : Nat → Nat → R) : ∀ D, RdG K [] b Φ D = K.zero
  | 0 => rfl
  | D + 1 => by
    show K.add K.zero (dotG K b [] (tr Φ) (D + 1)) = K.zero
    rw [dotG_nil_r]
    lib_ring

theorem RdG_nil_r (a : List R) (Φ : Nat → Nat → R) : ∀ D, RdG K a [] Φ D = K.zero
  | 0 => dotG_nil_r K a Φ 0
  | D + 1 => by
    show K.add (dotG K a [] Φ (D + 1)) K.zero = K.zero
    rw [dotG_nil_r]
    lib_ring

/-- **peeling** -/
theorem RdG_cons (x y : R) (a b : List R) (Φ : Nat → Nat → R) :
    ∀ D, RdG K (x :: a) (y :: b) Φ D = K.add (RdG K a b (sh Φ) D) (pkG K x y a b Φ D)
  | 0 => by
    show dotG K (x :: a) (y :: b) Φ 0 = K.add (dotG K a b (sh Φ) 0) (K.mul x (K.mul y (Φ 0 0)))
    rw [dotG_cons]
    show K.add (K.mul x (K.mul y (Φ 0 0))) (dotG K a b (sh Φ) 0) = _
    exact K.add_comm _ _
  | D + 1 => by
    show K.add (dotG K (x :: a) (y :: b) Φ (D + 1)) (dotG K (y :: b) (x :: a) (tr Φ) (D + 1))
      = K.add (K.add (dotG K a b (sh Φ) (D + 1)) (dotG K b a (tr (sh Φ)) (D + 1)))
          (K.add (K.mul x (K.mul (co K b D) (Φ 0 (D + 1)))) (K.mul y (K.mul (co K a D) (Φ (D + 1) 0))))
    rw [dotG_cons, dotG_cons]
    show K.add (K.add (K.mul x (K.mul (co K b D) (Φ 0 (D + 1)))) (dotG K a b (sh Φ) (D + 1)))
      (K.add (K.mul y (K.mul (co K a D) (Φ (D + 1) 0))) (dotG K b a (tr (sh Φ)) (D + 1))) = _
    generalize K.mul x (K.mul (co K b D) (Φ 0 (D + 1))) = u
    generalize K.mul y (K.mul (co K a D) (Φ (D + 1) 0)) = v
    generalize dotG K a b (sh Φ) (D + 1) = s
    generalize dotG K b a (tr (sh Φ)) (D + 1) = t
    lib_ring

theorem corrG_cons (x y : R) (a b : List R) (Φ : Nat → Nat → R) :
    corrG K (x :: a) (y :: b) Φ = K.add (K.add (K.add (K.mul x (K.mul y (Φ 0 0)))
      (K.mul x (dot K 0 b (fun k => Φ 0 (k + 1))))) (K.mul y (dot K 0 a (fun j => Φ (j + 1) 0))))
      (corrG K a b (sh Φ)) := by
  have e1 : dot K 0 (y :: b) (fun k => Φ 0 k) = K.add (K.mul y (Φ 0 0)) (dot K 0 b (fun k => Φ 0 (k + 1))) := by
    show K.add (K.mul y (Φ 0 0)) (dot K 1 b (fun k => Φ 0 k)) = _
    rw [Fusion.dot_succ]
  have e2 : ∀ j, dot K 0 (y :: b) (fun k => Φ (j + 1) k)
      = K.add (K.mul y (Φ (j + 1) 0)) (dot K 0 b (fun k => sh Φ j k)) := by
    intro j
    show K.add (K.mul y (Φ (j + 1) 0)) (dot K 1 b (fun k => Φ (j + 1) k)) = _
    rw [Fusion.dot_succ]
    rfl
  show K.add (K.mul x (dot K 0 (y :: b) (fun k => Φ 0 k))) (dot K 1 a (fun j => dot K 0 (y :: b) (fun k => Φ j k))) = _
  rw [Fusion.dot_succ, e1, dot_ext K (fun j => dot K 0 (y :: b) (fun k => Φ (j + 1) k)) _ e2 0 a, dot_fadd, dot_fsmul]
  show K.add (K.mul x (K.add (K.mul y (Φ 0 0)) (dot K 0 b (fun k => Φ 0 (k + 1)))))
      (K.add (K.mul y (dot K 0 a (fun j => Φ (j + 1) 0))) (corrG K a b (sh Φ))) = _
  generalize dot K 0 b (fun k => Φ 0 (k + 1)) = P
  generalize dot K 0 a (fun j => Φ (j + 1) 0) = P'
  generalize corrG K a b (sh Φ) = C
  lib_ring

/-- a list-weighted sum from 0 extends to any bound past the list -/
theorem dot0_B (L : List R) (h : Nat → R) (B : Nat) (hB : L.length ≤ B) :
    dot K 0 L h = QBinom.sumN K (fun i => K.mul (co K L i) (h i)) B := by
  rw [dot_sum, QBinom.sumN_ext K _ (fun i => K.mul (co K L i) (h i)) (fun i => by rw [Nat.zero_add]) L.length]
  match le_ex _ _ hB with
  | ⟨k, hk⟩ =>
    rw [hk]
    exact (sumN_stab K (fun i => K.mul (co K L i) (h i)) _ (fun T hT => by
      show K.mul (co K L T) (h T) = K.zero
      rw [co_ge' K _ T hT]; lib_ring) k).symm

/-- **a double list sum by distance** -/
theorem corr_sumG : ∀ (a b : List R) (Φ : Nat → Nat → R) (B : Nat), a.length ≤ B → b.length ≤ B →
    corrG K a b Φ = QBinom.sumN K (fun D => RdG K a b Φ D) B
  | [], b, Φ, B, _, _ => by
    rw [sumN_zero_fn K _ (fun D => RdG_nil_l K b Φ D)]
    rfl
  | _ :: a, [], Φ, B, _, _ => by
    rw [sumN_zero_fn K _ (fun D => RdG_nil_r K _ Φ D)]
    exact dot_zero_fn K _ 0
  | _ :: _, _ :: _, _, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | x :: a, y :: b, Φ, B + 1, ha, hb => by
    have ha' : a.length ≤ B := Nat.le_of_succ_le_succ ha
    have hb' : b.length ≤ B := Nat.le_of_succ_le_succ hb
    rw [corrG_cons, corr_sumG a b (sh Φ) (B + 1) (Nat.le_succ_of_le ha') (Nat.le_succ_of_le hb'),
      QBinom.sumN_ext K (fun D => RdG K (x :: a) (y :: b) Φ D)
        (fun D => K.add (RdG K a b (sh Φ) D) (pkG K x y a b Φ D)) (RdG_cons K x y a b Φ) (B + 1),
      QBinom.sumN_add, sumN_front K (fun D => pkG K x y a b Φ D),
      dot0_B K b (fun k => Φ 0 (k + 1)) B hb', dot0_B K a (fun j => Φ (j + 1) 0) B ha']
    show _ = K.add _ (K.add (K.mul x (K.mul y (Φ 0 0)))
      (QBinom.sumN K (fun i => K.add (K.mul x (K.mul (co K b i) (Φ 0 (i + 1))))
        (K.mul y (K.mul (co K a i) (Φ (i + 1) 0)))) B))
    rw [QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul]
    generalize QBinom.sumN K (fun i => K.mul (co K b i) (Φ 0 (i + 1))) B = P
    generalize QBinom.sumN K (fun i => K.mul (co K a i) (Φ (i + 1) 0)) B = P'
    generalize QBinom.sumN K (fun D => RdG K a b (sh Φ) D) (B + 1) = C
    lib_ring

end CgCorrG

#print axioms CgCorrG.dotG_cons
#print axioms CgCorrG.RdG_cons
#print axioms CgCorrG.corrG_cons
#print axioms CgCorrG.dot0_B
#print axioms CgCorrG.corr_sumG
