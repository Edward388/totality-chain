/-
  lib/SU2LevelPos.lean — T46 shared library: reflection positivity of the SU(2) level k counts with marked points
  (lib/SU2LevelSurf, lib/SU2LevelConv).
    rv, Ch_rv      list reversal;  Ch k (rv l) i n = Ch k l n i
    Ch_hp          handles commute with chains
    pair           Sf k (g + h) (l ++ rv m) 0 = Σ_(x≤k) Sf k g l x * Sf k h m x
    refl_sq        Sf k (g + g) (l ++ rv l) 0 = Σ_(x≤k) (Sf k g l x)^2
    refl_cs        (Sf k (g + h) (l ++ rv m) 0)^2 ≤ Sf k (g + g) (l ++ rv l) 0 * Sf k (h + h) (m ++ rv m) 0
    gram           Σ_(i,j<N) c_i c_j Σ_x v_i(x) v_j(x) = Σ_x (Σ_i c_i v_i(x))^2 in any commutative ring
    refl_pos       the matrix of the counts Sf k (g_i + g_j) (l_i ++ rv l_j) 0 is a sum of squares
    pos_check      spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSurf
import lib.SU2LevelConv
import lib.SU2WalkSpec
import lib.SU2Quad

namespace LibSU2LevelPos
open DetChain LibRing LibSU2WalkImages LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelSurf LibSU2LevelConv LibSU2SMatrix LibSU2WalkSpec LibSU2Quad

def rv : List Nat → List Nat
  | [] => []
  | a :: l => rv l ++ [a]

/-- **The reversed chain is the transposed matrix.** -/
theorem Ch_rv (k : Nat) : ∀ l i n, i ≤ k → n ≤ k → Ch k (rv l) i n = Ch k l n i
  | [], i, n, _, _ => LibSU2PathSym.dl_symm i n
  | a :: l, i, n, hi, hn => by
    show Ch k (rv l ++ [a]) i n = sN (fun m => fus k n a m * Ch k l m i) (k + 1)
    rw [Ch_append k [a] n (rv l) i hi]
    refine sN_congr_lt _ _ _ (fun m hm => ?_)
    have h := Nat.le_of_lt_succ hm
    show Ch k (rv l) i m * Ch k [a] m n = _
    rw [Ch_rv k l i m hi h, Ch_one k m a n hn, fus_rev k m a n]; exact Nat.mul_comm _ _

theorem Ch_hp (k g : Nat) (l : List Nat) (i n : Nat) (hi : i ≤ k) (hn : n ≤ k) :
    sN (fun m => Ch k l i m * Hp k g m n) (k + 1) = sN (fun m => Hp k g i m * Ch k l m n) (k + 1) := by
  rw [sN_congr_lt (fun m => Ch k l i m * Hp k g m n) (fun m => Mu k (Ch k l 0) i m * Mu k (Hp k g 0) m n) (k + 1)
      (fun m hm => by rw [Ch_mu k l i m hi (Nat.le_of_lt_succ hm), Hp_mu k g m n (Nat.le_of_lt_succ hm) hn]),
    Mu_commute k _ _ i n hi hn]
  exact sN_congr_lt _ _ _ (fun m hm => by
    rw [← Ch_mu k l m n (Nat.le_of_lt_succ hm) hn, ← Hp_mu k g i m hi (Nat.le_of_lt_succ hm)])

/-- **Cutting a surface with marked points into two halves.** -/
theorem pair (k g h : Nat) (l m : List Nat) : Sf k (g + h) (l ++ rv m) 0 = sN (fun x => Sf k g l x * Sf k h m x) (k + 1) := by
  have half : ∀ x, x ≤ k → Sf k h m x = sN (fun b => Hp k h x b * Ch k (rv m) b 0) (k + 1) := fun x hx => by
    rw [Sf_slide k h m x hx]
    refine sN_congr_lt _ _ _ (fun b hb => ?_)
    have hb' := Nat.le_of_lt_succ hb
    show Ch k m 0 b * Hp k h b x = _
    rw [Ch_rv k m b 0 hb' (Nat.zero_le k), Hp_symm k h x b hx hb']; exact Nat.mul_comm _ _
  have inner : ∀ a, a ≤ k → sN (fun x => Ch k l a x * sN (fun b => Hp k h x b * Ch k (rv m) b 0) (k + 1)) (k + 1)
      = sN (fun x => Hp k h a x * Ch k (l ++ rv m) x 0) (k + 1) := fun a ha => by
    rw [sN_assoc (Ch k l a) (Hp k h) (fun b => Ch k (rv m) b 0) (k + 1),
      sN_congr_lt _ (fun b => sN (fun x => Hp k h a x * Ch k l x b) (k + 1) * Ch k (rv m) b 0) (k + 1)
        (fun b hb => congrArg (· * Ch k (rv m) b 0) (Ch_hp k h l a b ha (Nat.le_of_lt_succ hb))),
      ← sN_assoc (Hp k h a) (Ch k l) (fun b => Ch k (rv m) b 0) (k + 1)]
    exact sN_congr_lt _ _ _ (fun x hx => by rw [Ch_append k (rv m) 0 l x (Nat.le_of_lt_succ hx)])
  rw [sN_congr_lt (fun x => Sf k g l x * Sf k h m x)
      (fun x => sN (fun a => Hp k g 0 a * Ch k l a x) (k + 1) * sN (fun b => Hp k h x b * Ch k (rv m) b 0) (k + 1)) (k + 1)
      (fun x hx => by rw [half x (Nat.le_of_lt_succ hx)]; rfl),
    ← sN_assoc (Hp k g 0) (Ch k l) (fun x => sN (fun b => Hp k h x b * Ch k (rv m) b 0) (k + 1)) (k + 1),
    sN_congr_lt _ (fun a => Hp k g 0 a * sN (fun x => Hp k h a x * Ch k (l ++ rv m) x 0) (k + 1)) (k + 1)
      (fun a ha => congrArg (Hp k g 0 a * ·) (inner a (Nat.le_of_lt_succ ha))),
    sN_assoc (Hp k g 0) (Hp k h) (fun x => Ch k (l ++ rv m) x 0) (k + 1)]
  exact sN_congr _ _ (fun x => by rw [Hp_add k h x g 0 (Nat.zero_le k)]) _

/-- **A surface glued to its mirror image: a sum of squares.** -/
theorem refl_sq (k g : Nat) (l : List Nat) : Sf k (g + g) (l ++ rv l) 0 = sN (fun x => Sf k g l x * Sf k g l x) (k + 1) := pair k g g l l

/-- **Cauchy-Schwarz for the reflected counts.** -/
theorem refl_cs (k g h : Nat) (l m : List Nat) : Sf k (g + h) (l ++ rv m) 0 * Sf k (g + h) (l ++ rv m) 0
    ≤ Sf k (g + g) (l ++ rv l) 0 * Sf k (h + h) (m ++ rv m) 0 := by
  rw [pair k g h l m, refl_sq k g l, refl_sq k h m]; exact cs _ _ _

section
variable {R : Type} (K : CRing R)

/-- **Gram matrices are sums of squares.** -/
theorem gram (c : Nat → R) (v : Nat → Nat → R) (N : Nat) : ∀ M,
    sS K (fun i => sS K (fun j => K.mul (K.mul (c i) (c j)) (sS K (fun x => K.mul (v i x) (v j x)) M)) N) N
      = sS K (fun x => K.mul (sS K (fun i => K.mul (c i) (v i x)) N) (sS K (fun i => K.mul (c i) (v i x)) N)) M
  | 0 => by
    show _ = K.zero
    exact (sS_congr K _ (fun _ => K.zero) (fun i => (sS_congr K _ (fun _ => K.zero) (fun j => by
      show K.mul _ K.zero = K.zero; generalize K.mul (c i) (c j) = y; lib_ring) N).trans (sS_zero K N)) N).trans (sS_zero K N)
  | M + 1 => by
    have row : ∀ i, sS K (fun j => K.mul (K.mul (c i) (c j)) (sS K (fun x => K.mul (v i x) (v j x)) (M + 1))) N
        = K.add (sS K (fun j => K.mul (K.mul (c i) (c j)) (sS K (fun x => K.mul (v i x) (v j x)) M)) N)
          (K.mul (K.mul (c i) (v i M)) (sS K (fun j => K.mul (c j) (v j M)) N)) := fun i => by
      rw [← sS_mul_left, ← sS_add]
      exact sS_congr K _ _ (fun j => by
        show K.mul _ (K.add (K.mul (v i M) (v j M)) _) = _
        generalize sS K (fun x => K.mul (v i x) (v j x)) M = s
        generalize c i = a; generalize c j = b; generalize v i M = p; generalize v j M = q; lib_ring) N
    rw [sS_congr K _ _ row N, sS_add, gram c v N M]
    rw [sS_mul_right K _ (fun i => K.mul (c i) (v i M)) N]
    show _ = K.add _ (sS K (fun x => K.mul (sS K (fun i => K.mul (c i) (v i x)) N) (sS K (fun i => K.mul (c i) (v i x)) N)) M)
    exact K.add_comm _ _

/-- **Reflection positivity with ring coefficients: the quadratic form of the reflected counts is a sum of squares.** -/
theorem refl_pos (k N : Nat) (c : Nat → R) (g : Nat → Nat) (l : Nat → List Nat) :
    sS K (fun i => sS K (fun j => K.mul (K.mul (c i) (c j)) (castN K (Sf k (g i + g j) (l i ++ rv (l j)) 0))) N) N
      = sS K (fun x => K.mul (sS K (fun i => K.mul (c i) (castN K (Sf k (g i) (l i) x))) N)
          (sS K (fun i => K.mul (c i) (castN K (Sf k (g i) (l i) x))) N)) (k + 1) := by
  rw [← gram K c (fun i x => castN K (Sf k (g i) (l i) x)) N (k + 1)]
  refine sS_congr K _ _ (fun i => sS_congr K _ _ (fun j => congrArg (K.mul _) ?_) N) N
  rw [pair k (g i) (g j) (l i) (l j), csum K _ (k + 1)]
  exact sS_congr K _ _ (fun x => cmul K _ _) (k + 1)

end

/-- **Spot checks.** -/
theorem pos_check : rv [1, 2, 3] = [3, 2, 1] ∧ Sf 3 0 ([1, 2] ++ rv [1, 2]) 0 = 2 ∧ Sf 2 2 ([1, 1] ++ rv [2]) 0 = 16 ∧
    Sf 2 2 ([1, 1] ++ rv [1, 1]) 0 = 32 ∧ Sf 2 2 ([2] ++ rv [2]) 0 = 10 := by decide

end LibSU2LevelPos

#print axioms LibSU2LevelPos.Ch_rv
#print axioms LibSU2LevelPos.Ch_hp
#print axioms LibSU2LevelPos.pair
#print axioms LibSU2LevelPos.refl_sq
#print axioms LibSU2LevelPos.refl_cs
#print axioms LibSU2LevelPos.gram
#print axioms LibSU2LevelPos.refl_pos
#print axioms LibSU2LevelPos.pos_check
