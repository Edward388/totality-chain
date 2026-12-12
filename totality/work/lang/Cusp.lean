/-
  lang/Cusp — the cuspidal condition (rung L4d of the LGL statement), with the constant term written as a limit of
  Riemann sums.
  For the standard parabolic with blocks (a, n − a) the unipotent radical is U ≅ M_(a × (n−a))(F), and
  U(F)\U(A_F) ≅ ((F\A_F))^(a(n−a)) with F\A_F ≅ (ℝ/ℤ × Ẑ)^d in the coordinates 1, x, …, x^(d−1) of AdeleQ.
  For fixed g, u ↦ φ(u g) is invariant under an open subgroup U(N₀ Ô), so for every multiple N' of N₀ the
  integral over the finite part is the average over residues mod N'; the real part is the limit of dyadic
  Riemann sums (lib/RiemannDyadic: Riemann sums of a continuous function on dyadic grids are Cauchy).
    tuples b D            all D-tuples with entries < b
    unip F n a m u r      the unipotent matrix 1 + X, X in the block (i < a ≤ j), coordinate (i, j, t) with real part
                          u_(i,j,t) / 2^m and finite part r_(i,j,t)
    riemannCT F n a φ g m N'   the Riemann sum 2^(−mD) N'^(−D) Σ_u Σ_r φ(unip u r · g), D = a(n−a)d
    CuspAt F n a φ g      some N₀ ≥ 1 such that for every c ≥ 1 the sums with N' = N₀ c tend to 0 as m → ∞
    Cuspidal F n φ        CuspAt for every 1 ≤ a < n and every g ∈ GL_n(A_F)
  Lean 4 core plus lang/AutForm2; definitions, no axioms.
-/
import lang.AutForm2

namespace Cusp

open DetChain NumField AdeleQ LevelK AutForm AutForm2

/-- all D-tuples (as lists) with entries < b. -/
def tuples (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | D + 1 => (tuples b D).flatMap (fun t => (List.range b).map (fun x => x :: t))

/-- the entry k of a list of naturals (0 past the end). -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => nthN l k

/-- the unipotent matrix: identity plus the block i < a ≤ j, coordinate t of entry (i, j) with real part
  u_k / 2^m and finite part r_k, k = ((i (n − a) + (j − a)) d + t). -/
def unip (F : NF) (n a m : Nat) (u r : List Nat) : MatA :=
  let d := degZ F.f
  (List.range n).map (fun i => (List.range n).map (fun j =>
    if i == j then afOneF F
    else if i < a && a ≤ j && j < n then
      (List.range d).map (fun t =>
        let k := (i * (n - a) + (j - a)) * d + t
        ((LibCauchy.constS (LibRat.normQ (Int.ofNat (nthN u k)) (2 ^ m) (pow2_pos m)) : Nat → LibRat.Q),
          afQ (Int.ofNat (nthN r k)) 0))
    else afZeroF F))

/-- 0 < a b for positive a, b (by cases, no library lemma). -/
theorem posMul : ∀ a b : Nat, 0 < a → 0 < b → 0 < a * b
  | _ + 1, _ + 1, _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- 0 < b ^ D for positive b. -/
theorem powPos (b : Nat) (hb : 0 < b) : ∀ D : Nat, 0 < b ^ D
  | 0 => Nat.succ_pos 0
  | D + 1 => posMul (b ^ D) b (powPos b hb D) hb

/-- the complex zero. -/
def cZero : Cq := LibCxReal.complexQ.zero

/-- Σ over a list of complex numbers. -/
def cSum : List Cq → Cq
  | [] => cZero
  | z :: l => cAdd z (cSum l)

/-- the Riemann sum of the constant term: 2^(−mD) N'^(−D) Σ_u Σ_r φ(unip u r · g), D = a (n − a) d. -/
def riemannCT (F : NF) (n a : Nat) (φ : MatA → Cq) (g : MatA) (m N' : Nat) : Cq :=
  let D := a * (n - a) * degZ F.f
  cScale (LibRat.normQ 1 ((2 ^ m) ^ D * (N' + 1) ^ D) (posMul _ _ (powPos (2 ^ m) (pow2_pos m) D)
      (powPos (N' + 1) (Nat.succ_pos N') D)))
    (cSum ((tuples (2 ^ m) D).flatMap (fun u => (tuples (N' + 1) D).map (fun r =>
      φ (mmA F n (unip F n a m u r) g)))))

/-- **the constant term along the (a, n − a) parabolic vanishes at g**: for some level N₀ (N' + 1 = N₀ c, c ≥ 1)
  the Riemann sums tend to 0. -/
def CuspAt (F : NF) (n a : Nat) (φ : MatA → Cq) (g : MatA) : Prop :=
  Exists fun N0 : Nat => ∀ c : Nat, CTo (fun m => riemannCT F n a φ g m ((N0 + 1) * (c + 1) - 1)) cZero

/-- **φ is cuspidal**. -/
def Cuspidal (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  ∀ a : Nat, 1 ≤ a → a < n → ∀ g : MatA, InGL F n g → CuspAt F n a φ g

end Cusp

#print axioms Cusp.tuples
#print axioms Cusp.nthN
#print axioms Cusp.unip
#print axioms Cusp.posMul
#print axioms Cusp.powPos
#print axioms Cusp.cZero
#print axioms Cusp.cSum
#print axioms Cusp.riemannCT
#print axioms Cusp.CuspAt
#print axioms Cusp.Cuspidal
