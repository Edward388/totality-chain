/-
  ym/TwMono — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 70): the determinant of a closed chain grows with
  its diagonal.
  st p b is the 2 × 2 matrix which takes (u, v) to (p u − b v, u), pr p b s n the product of the first n of them, s the square of the link which closes the
  chain.  For p ≥ 2 and 0 ≤ b ≤ 1 they keep the cone 0 ≤ v ≤ u.
    cone     the products keep the cone
    trm      **tr (W pr p n) ≤ tr (W pr p' n) for p ≤ p' and every W which keeps the cone**
    ent      the entries of the products are the determinants of ym/TwPiv
    mono     **C_{N+2} − s F_N grows with the diagonal**, F the determinant without the site 0
    bar      **with p_{i+1} ≤ ρ_{i+1} + σ_i, p_0 ≤ ρ_0 + σ_{N+1} and the squares of the links ρ_i σ_i: C_{N+2} − s F_N ≤ Π ρ + Π σ**
  So for a closed chain a barrier with an inequality is enough.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwClos

namespace TwMono

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwTwo (Pi)
open TwClos (lk F)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a matrix with two rows -/
structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def mm (x y : M2 R) : M2 R := ⟨K.add (K.mul x.a y.a) (K.mul x.b y.c), K.add (K.mul x.a y.b) (K.mul x.b y.d), K.add (K.mul x.c y.a) (K.mul x.d y.c), K.add (K.mul x.c y.b) (K.mul x.d y.d)⟩
def tr (x : M2 R) : R := K.add x.a x.d
def st (p b : R) : M2 R := ⟨p, K.neg b, K.one, K.zero⟩
def id2 : M2 R := ⟨K.one, K.zero, K.zero, K.one⟩
/-- the links seen from the later site -/
def be (b : Nat → R) (s : R) : Nat → R
  | 0 => s
  | n + 1 => b n
def pr (p b : Nat → R) (s : R) : Nat → M2 R
  | 0 => id2 K
  | n + 1 => mm K (st K (p n) (be b s n)) (pr p b s n)

/-- the matrix keeps the cone -/
def Cn (W : M2 R) : Prop := ∀ u v, O.le K.zero v → O.le v u →
  O.le K.zero (K.add (K.mul W.c u) (K.mul W.d v)) ∧ O.le (K.add (K.mul W.c u) (K.mul W.d v)) (K.add (K.mul W.a u) (K.mul W.b v))

theorem cn_id : Cn K O (id2 K) := fun u v v0 h => ⟨O.le_trans _ _ _ v0 (R2aAbs.leq K O _ _ (by
    show v = K.add (K.mul K.zero u) (K.mul K.one v)
    lib_ring)), of_cert K O _ _ _ (to_sub K O _ _ h) (by
    show K.add (K.add (K.mul K.one u) (K.mul K.zero v)) (K.neg (K.add (K.mul K.zero u) (K.mul K.one v))) = _
    lib_ring)⟩

theorem cn_st (h1 : O.le K.zero K.one) (p b : R) (hp : O.le (tw K) p) (b1 : O.le b K.one) : Cn K O (st K p b) := fun u v v0 h => by
  have u0 := O.le_trans _ _ _ v0 h
  refine ⟨O.le_trans _ _ _ u0 (R2aAbs.leq K O _ _ (by
    show u = K.add (K.mul K.one u) (K.mul K.zero v)
    lib_ring)), of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ u0 (to_sub K O _ _ hp)) (O.mul_nonneg _ _ v0 (to_sub K O _ _ b1))) (to_sub K O _ _ h)) ?_⟩
  show K.add (K.add (K.mul p u) (K.mul (K.neg b) v)) (K.neg (K.add (K.mul K.one u) (K.mul K.zero v))) = _
  unfold tw
  lib_ring

theorem cn_mm (x y : M2 R) (hx : Cn K O x) (hy : Cn K O y) : Cn K O (mm K x y) := fun u v v0 h => by
  have a := hy u v v0 h
  have b := hx _ _ a.1 a.2
  have e1 : K.add (K.mul (mm K x y).c u) (K.mul (mm K x y).d v) = K.add (K.mul x.c (K.add (K.mul y.a u) (K.mul y.b v))) (K.mul x.d (K.add (K.mul y.c u) (K.mul y.d v))) := by
    dsimp only [mm]
    lib_ring
  have e2 : K.add (K.mul (mm K x y).a u) (K.mul (mm K x y).b v) = K.add (K.mul x.a (K.add (K.mul y.a u) (K.mul y.b v))) (K.mul x.b (K.add (K.mul y.c u) (K.mul y.d v))) := by
    dsimp only [mm]
    lib_ring
  rw [e1, e2]
  exact b

theorem be1 (b : Nat → R) (s : R) (hb : ∀ n, O.le (b n) K.one) (hs : O.le s K.one) : ∀ n, O.le (be b s n) K.one
  | 0 => hs
  | n + 1 => hb n

/-- **the products keep the cone** -/
theorem cone (h1 : O.le K.zero K.one) (p b : Nat → R) (s : R) (hp : ∀ n, O.le (tw K) (p n)) (hb : ∀ n, O.le (b n) K.one) (hs : O.le s K.one) : ∀ n, Cn K O (pr K p b s n)
  | 0 => cn_id K O
  | n + 1 => cn_mm K O _ _ (cn_st K O h1 _ _ (hp n) (be1 K O b s hb hs n)) (cone h1 p b s hp hb hs n)

theorem tr_as (x y z : M2 R) : tr K (mm K x (mm K y z)) = tr K (mm K (mm K x y) z) := by
  dsimp only [tr, mm]
  lib_ring

/-- **the trace grows with the diagonal** -/
theorem trm (h1 : O.le K.zero K.one) (p p' b : Nat → R) (s : R) (hp : ∀ n, O.le (tw K) (p n)) (hpp : ∀ n, O.le (p n) (p' n)) (hb : ∀ n, O.le (b n) K.one) (hs : O.le s K.one) :
    ∀ n W, Cn K O W → O.le (tr K (mm K W (pr K p b s n))) (tr K (mm K W (pr K p' b s n)))
  | 0, _, _ => O.le_refl _
  | n + 1, W, hW => by
    have q := trm h1 p p' b s hp hpp hb hs n (mm K W (st K (p' n) (be b s n))) (cn_mm K O _ _ hW (cn_st K O h1 _ _ (O.le_trans _ _ _ (hp n) (hpp n)) (be1 K O b s hb hs n)))
    rw [← tr_as, ← tr_as] at q
    refine O.le_trans _ _ _ ?_ q
    -- the vector W e_1 is in the cone
    have w := hW K.one K.zero (O.le_refl _) h1
    have y := cone K O h1 p b s hp hb hs n _ _ w.1 w.2
    have y0 := O.le_trans _ _ _ y.1 y.2
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (hpp n)) y0) ?_
    show K.add (tr K (mm K W (mm K (st K (p' n) (be b s n)) (pr K p b s n)))) (K.neg (tr K (mm K W (mm K (st K (p n) (be b s n)) (pr K p b s n))))) = _
    generalize pr K p b s n = Y
    generalize be b s n = l
    dsimp only [tr, mm, st]
    lib_ring

/-- **the entries** -/
theorem ent (p b : Nat → R) (s : R) : ∀ n, ((pr K p b s (n + 1)).a = C K p b (n + 1) ∧ (pr K p b s (n + 1)).c = C K p b n) ∧
    (pr K p b s (n + 1)).b = K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) n)) ∧
    ((pr K p b s (n + 2)).a = C K p b (n + 2) ∧ (pr K p b s (n + 2)).c = C K p b (n + 1)) ∧
    (pr K p b s (n + 2)).b = K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1))) ∧ (pr K p b s (n + 2)).d = K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) n))
  | 0 => by
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show K.add (K.mul (p 0) K.one) (K.mul (K.neg s) K.zero) = p 0
      lib_ring
    · show K.add (K.mul K.one K.one) (K.mul K.zero K.zero) = K.one
      lib_ring
    · show K.add (K.mul (p 0) K.zero) (K.mul (K.neg s) K.one) = K.neg (K.mul s K.one)
      lib_ring
    · show K.add (K.mul (p 1) (K.add (K.mul (p 0) K.one) (K.mul (K.neg s) K.zero))) (K.mul (K.neg (b 0)) (K.add (K.mul K.one K.one) (K.mul K.zero K.zero))) =
        K.add (K.mul (p 1) (p 0)) (K.neg (K.mul (b 0) K.one))
      lib_ring
    · show K.add (K.mul K.one (K.add (K.mul (p 0) K.one) (K.mul (K.neg s) K.zero))) (K.mul K.zero (K.add (K.mul K.one K.one) (K.mul K.zero K.zero))) = p 0
      lib_ring
    · show K.add (K.mul (p 1) (K.add (K.mul (p 0) K.zero) (K.mul (K.neg s) K.one))) (K.mul (K.neg (b 0)) (K.add (K.mul K.one K.zero) (K.mul K.zero K.one))) = K.neg (K.mul s (p 1))
      lib_ring
    · show K.add (K.mul K.one (K.add (K.mul (p 0) K.zero) (K.mul (K.neg s) K.one))) (K.mul K.zero (K.add (K.mul K.one K.zero) (K.mul K.zero K.one))) = K.neg (K.mul s K.one)
      lib_ring
  | n + 1 => by
    obtain ⟨⟨_, _⟩, h3, ⟨h4, h5⟩, h6, h7⟩ := ent p b s n
    refine ⟨⟨h4, h5⟩, h6, ⟨?_, ?_⟩, ?_, ?_⟩
    · show K.add (K.mul (p (n + 2)) (pr K p b s (n + 2)).a) (K.mul (K.neg (b (n + 1))) (pr K p b s (n + 2)).c) = _
      rw [h4, h5]
      show K.add (K.mul (p (n + 2)) (C K p b (n + 2))) (K.mul (K.neg (b (n + 1))) (C K p b (n + 1))) = K.add (K.mul (p (n + 2)) (C K p b (n + 2))) (K.neg (K.mul (b (n + 1)) (C K p b (n + 1))))
      generalize C K p b (n + 2) = u
      generalize C K p b (n + 1) = v
      lib_ring
    · show K.add (K.mul K.one (pr K p b s (n + 2)).a) (K.mul K.zero (pr K p b s (n + 2)).c) = _
      rw [h4, h5]
      show K.add (K.mul K.one (C K p b (n + 2))) (K.mul K.zero (C K p b (n + 1))) = (C K p b (n + 2))
      generalize C K p b (n + 2) = u
      generalize C K p b (n + 1) = v
      lib_ring
    · show K.add (K.mul (p (n + 2)) (pr K p b s (n + 2)).b) (K.mul (K.neg (b (n + 1))) (pr K p b s (n + 2)).d) = _
      rw [h6, h7]
      show K.add (K.mul (p (n + 2)) (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1))))) (K.mul (K.neg (b (n + 1))) (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) n)))) = K.neg (K.mul s (K.add (K.mul (p (n + 2)) (C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1))) (K.neg (K.mul (b (n + 1)) (C K (fun i => p (i + 1)) (fun i => b (i + 1)) n)))))
      generalize C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1) = u
      generalize C K (fun i => p (i + 1)) (fun i => b (i + 1)) n = v
      lib_ring
    · show K.add (K.mul K.one (pr K p b s (n + 2)).b) (K.mul K.zero (pr K p b s (n + 2)).d) = _
      rw [h6, h7]
      show K.add (K.mul K.one (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1))))) (K.mul K.zero (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) n)))) = K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1)))
      generalize C K (fun i => p (i + 1)) (fun i => b (i + 1)) (n + 1) = u
      generalize C K (fun i => p (i + 1)) (fun i => b (i + 1)) n = v
      lib_ring

theorem tr_C (p b : Nat → R) (s : R) (N : Nat) : tr K (mm K (id2 K) (pr K p b s (N + 2))) =
    K.add (C K p b (N + 2)) (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) N))) := by
  obtain ⟨_, _, ⟨h4, _⟩, _, h7⟩ := ent K p b s N
  rw [← h4, ← h7]
  dsimp only [tr, mm, id2]
  lib_ring

/-- **the determinant of the closed chain grows with the diagonal** -/
theorem mono (h1 : O.le K.zero K.one) (p p' b : Nat → R) (s : R) (hp : ∀ n, O.le (tw K) (p n)) (hpp : ∀ n, O.le (p n) (p' n)) (hb : ∀ n, O.le (b n) K.one) (hs : O.le s K.one) (N : Nat) :
    O.le (K.add (C K p b (N + 2)) (K.neg (K.mul s (C K (fun i => p (i + 1)) (fun i => b (i + 1)) N))))
      (K.add (C K p' b (N + 2)) (K.neg (K.mul s (C K (fun i => p' (i + 1)) (fun i => b (i + 1)) N)))) := by
  rw [← tr_C, ← tr_C]
  exact trm K O h1 p p' b s hp hpp hb hs (N + 2) _ (cn_id K O)

/-- **a barrier for a closed chain** -/
theorem bar (h1 : O.le K.zero K.one) (p ρ σ : Nat → R) (N : Nat) (hp : ∀ n, O.le (tw K) (p n)) (p0 : O.le (p 0) (K.add (ρ 0) (σ (N + 1)))) (ps : ∀ n, O.le (p (n + 1)) (K.add (ρ (n + 1)) (σ n)))
    (hb : ∀ n, O.le (K.mul (ρ n) (σ n)) K.one) :
    O.le (K.add (C K p (lk K ρ σ) (N + 2)) (K.neg (K.mul (lk K ρ σ (N + 1)) (C K (fun i => p (i + 1)) (fun i => lk K ρ σ (i + 1)) N)))) (K.add (Pi K ρ (N + 2)) (Pi K σ (N + 2))) := by
  rw [← TwClos.clos]
  exact mono K O h1 p (TwClos.dg K ρ σ (σ (N + 1))) (lk K ρ σ) (lk K ρ σ (N + 1)) hp (fun n => by
    cases n with
    | zero => exact p0
    | succ n => exact ps n) hb (hb (N + 1)) N

end TwMono
#print axioms TwMono.cn_id
#print axioms TwMono.cn_st
#print axioms TwMono.cn_mm
#print axioms TwMono.be1
#print axioms TwMono.cone
#print axioms TwMono.tr_as
#print axioms TwMono.trm
#print axioms TwMono.ent
#print axioms TwMono.tr_C
#print axioms TwMono.mono
#print axioms TwMono.bar
