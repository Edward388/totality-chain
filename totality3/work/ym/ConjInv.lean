/-
  ym/ConjInv — T45C-CL1-G-e step (e3): the conjugation average is a class function.
  For f a polynomial in one matrix and the integrand f(X V X*) (ym/Reyn.conjM), the Haar integral of
  g -> f(g W g*) equals that of g -> f(g V g*) whenever W = Y V Y* for a point Y of G:
      h( f(X W X*) ) = h( f(X (Y V Y*) X*) ) = h( f((X Y) V (X Y)*) ) = h( f(X V X*) )
  (matrix algebra on rational matrices, then right invariance at a group point, ym/HaarPt.right_pt).
    MEq            equality of rational matrices on the entries i, j < N
    conjQ          X V X* on rational matrices
    conj_comp      (X Y) V (X Y)* = X (Y V Y*) X*
    mat_lo/mat_hi  the matrices at offsets 0 and 2N^2 read through mix
    mat_sub        the first matrix after the substitution X := A reads the entries of A
    conj_inv       h(specH tauW (f(X V X*))) = h(specH tauV (f(X V X*))) when V_W = Y V_V Y*, Y in G
  Lean 4 core only, no axioms.
-/
import ym.HaarPt
import ym.LeftStar
import ym.TrCyc
import ym.Reyn

namespace ConjInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH PlaqAlg MatEval

/-- equality on the entries below N -/
def MEq (N : Nat) (A B : CQ) : Prop := ∀ i j, i < N → j < N → A i j = B i j

theorem meq_refl (N : Nat) (A : CQ) : MEq N A A := fun _ _ _ _ => rfl

theorem meq_symm {N : Nat} {A B : CQ} (h : MEq N A B) : MEq N B A := fun i j hi hj => (h i j hi hj).symm

theorem meq_trans {N : Nat} {A B C : CQ} (h1 : MEq N A B) (h2 : MEq N B C) : MEq N A C :=
  fun i j hi hj => (h1 i j hi hj).trans (h2 i j hi hj)

theorem mul_congr (N : Nat) {A A' B B' : CQ} (hA : MEq N A A') (hB : MEq N B B') :
    MEq N (qMul N A B) (qMul N A' B') :=
  fun i j hi hj => qMul_ext N A A' B B' hA hB i j hi hj

theorem star_congr {N : Nat} {A A' : CQ} (h : MEq N A A') : MEq N (qStar A) (qStar A') := fun i j hi hj => by
  show ((A j i).1, ratR.neg (A j i).2) = ((A' j i).1, ratR.neg (A' j i).2)
  rw [h j i hj hi]

theorem assoc (N : Nat) (A B C : CQ) : MEq N (qMul N (qMul N A B) C) (qMul N A (qMul N B C)) :=
  fun i j _ _ => TrCyc.qMul_assoc N A B C i j

theorem star_mul (N : Nat) (A B : CQ) : MEq N (qStar (qMul N A B)) (qMul N (qStar B) (qStar A)) :=
  fun i j _ _ => TrCyc.qStar_mul N A B i j

/-- X V X* -/
def conjQ (N : Nat) (X V : CQ) : CQ := qMul N (qMul N X V) (qStar X)

theorem conj_congr (N : Nat) {X X' V V' : CQ} (hX : MEq N X X') (hV : MEq N V V') :
    MEq N (conjQ N X V) (conjQ N X' V') :=
  mul_congr N (mul_congr N hX hV) (star_congr hX)

/-- **(X Y) V (X Y)* = X (Y V Y*) X*** -/
theorem conj_comp (N : Nat) (X Y V : CQ) :
    MEq N (conjQ N (qMul N X Y) V) (conjQ N X (conjQ N Y V)) := by
  have s1 : MEq N (conjQ N (qMul N X Y) V) (qMul N (qMul N (qMul N X Y) V) (qMul N (qStar Y) (qStar X))) :=
    mul_congr N (meq_refl N _) (star_mul N X Y)
  have s2 : MEq N (qMul N (qMul N (qMul N X Y) V) (qMul N (qStar Y) (qStar X)))
      (qMul N (qMul N X (qMul N Y V)) (qMul N (qStar Y) (qStar X))) :=
    mul_congr N (assoc N X Y V) (meq_refl N _)
  have s3 : MEq N (qMul N (qMul N X (qMul N Y V)) (qMul N (qStar Y) (qStar X)))
      (qMul N X (qMul N (qMul N Y V) (qMul N (qStar Y) (qStar X)))) :=
    assoc N X (qMul N Y V) (qMul N (qStar Y) (qStar X))
  have s4 : MEq N (qMul N X (qMul N (qMul N Y V) (qMul N (qStar Y) (qStar X))))
      (qMul N X (qMul N (conjQ N Y V) (qStar X))) :=
    mul_congr N (meq_refl N X) (meq_symm (assoc N (qMul N Y V) (qStar Y) (qStar X)))
  have s5 : MEq N (qMul N X (qMul N (conjQ N Y V) (qStar X))) (conjQ N X (conjQ N Y V)) :=
    meq_symm (assoc N X (conjQ N Y V) (qStar X))
  exact meq_trans s1 (meq_trans s2 (meq_trans s3 (meq_trans s4 s5)))

theorem mat_lo (N : Nat) (σ ρ : Nat → Q) : MEq N (evCM (mix N σ ρ) (cmVar N 0)) (evCM σ (cmVar N 0)) :=
  fun i j hi hj => by
    rw [ev_cmVar, ev_cmVar, LeftStar.mix_lo N σ ρ _ (coord_lt0 N i j hi hj)]
    show (σ (0 + 2 * (i * N + j)), mix N σ ρ (0 + (2 * (i * N + j) + 1))) = _
    rw [LeftStar.mix_lo N σ ρ _ (coord_lt1 N i j hi hj)]
    rfl

theorem mat_hi (N : Nat) (σ ρ : Nat → Q) :
    MEq N (evCM (mix N σ ρ) (cmVar N (2 * N * N))) (evCM ρ (cmVar N (2 * N * N))) :=
  fun i j _ _ => by
    rw [ev_cmVar, ev_cmVar, LeftStar.mix_hi N σ ρ _]
    show (ρ (2 * N * N + 2 * (i * N + j)), mix N σ ρ (2 * N * N + (2 * (i * N + j) + 1))) = _
    rw [LeftStar.mix_hi N σ ρ _]
    rfl

/-- after X := A the first matrix reads the entries of A -/
theorem mat_sub (N : Nat) (ρ : Nat → Q) (A : CM) :
    MEq N (evCM (fun v => evP ρ (sMat N A v)) (cmVar N 0)) (evCM ρ A) := fun i j hi hj => by
  rw [ev_cmVar]
  show (evP ρ (sMat N A (0 + 2 * (i * N + j))), evP ρ (sMat N A (0 + 2 * (i * N + j) + 1))) = _
  rw [Nat.zero_add, SMatLook.look_re N A i j hi hj, SMatLook.look_im N A i j hi hj]
  rfl

theorem ev_conjM (N : Nat) (ρ : Nat → Q) :
    MEq N (evCM ρ (Reyn.conjM N)) (conjQ N (evCM ρ (cmVar N 0)) (evCM ρ (cmVar N (2 * N * N)))) :=
  fun i j hi hj => by
    show evCM ρ (cmMul N (cmMul N (cmVar N 0) (cmVar N (2 * N * N))) (cmStar (cmVar N 0))) i j = _
    exact (ev_cmMul ρ N _ _ i j).trans (qMul_ext N _ _ _ _ (fun a b _ _ => ev_cmMul ρ N _ _ a b)
      (fun a b _ _ => ev_cmStar ρ _ a b) i j hi hj)

theorem ev_XY (N : Nat) (ρ : Nat → Q) :
    MEq N (evCM ρ (cmMul N (cmVar N 0) (cmVar N (2 * N * N))))
      (qMul N (evCM ρ (cmVar N 0)) (evCM ρ (cmVar N (2 * N * N)))) :=
  fun i j _ _ => ev_cmMul ρ N _ _ i j

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **(e3) conjugation invariance of the average**: if the second matrix of τW is Y V Y*, with Y the second
    matrix of τ (a point of G) and V that of τV, the integrals of f(X V X*) agree -/
theorem conj_inv (f : MP) (τ τV τW : Nat → Q)
    (hY : ∀ g, g ∈ G.at (2 * G.N * G.N) → evP τ g = zeroQ)
    (hW : MEq G.N (evCM τW (cmVar G.N (2 * G.N * G.N)))
      (conjQ G.N (evCM τ (cmVar G.N (2 * G.N * G.N))) (evCM τV (cmVar G.N (2 * G.N * G.N))))) :
    h (specH G.N τW (atM G.N (Reyn.conjM G.N) f)) = h (specH G.N τV (atM G.N (Reyn.conjM G.N) f)) := by
  rw [← HaarPt.right_pt G h hh (specH G.N τV (atM G.N (Reyn.conjM G.N) f)) (specH_only _ _ _) τ hY]
  refine hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => ?_)
  rw [ev_specH, ev_specH]
  change evP (mix G.N σ τW) (atM G.N (Reyn.conjM G.N) f) =
    evP (mix G.N σ τ) (subst (sMat G.N (cmMul G.N (cmVar G.N 0) (cmVar G.N (2 * G.N * G.N))))
      (specH G.N τV (atM G.N (Reyn.conjM G.N) f)))
  rw [evP_subst, ev_specH]
  refine atM_ext G.N (Reyn.conjM G.N) (Reyn.conjM G.N) _ _ (fun i j hi hj => ?_) f
  have L : MEq G.N (evCM (mix G.N σ τW) (Reyn.conjM G.N))
      (conjQ G.N (evCM σ (cmVar G.N 0)) (conjQ G.N (evCM τ (cmVar G.N (2 * G.N * G.N)))
        (evCM τV (cmVar G.N (2 * G.N * G.N))))) :=
    meq_trans (ev_conjM G.N _) (conj_congr G.N (mat_lo G.N σ τW) (meq_trans (mat_hi G.N σ τW) hW))
  have X1 : MEq G.N
      (evCM (mix G.N (fun v => evP (mix G.N σ τ) (sMat G.N (cmMul G.N (cmVar G.N 0) (cmVar G.N (2 * G.N * G.N))) v)) τV)
        (cmVar G.N 0))
      (qMul G.N (evCM σ (cmVar G.N 0)) (evCM τ (cmVar G.N (2 * G.N * G.N)))) :=
    meq_trans (mat_lo G.N _ τV) (meq_trans (mat_sub G.N _ _)
      (meq_trans (ev_XY G.N _) (mul_congr G.N (mat_lo G.N σ τ) (mat_hi G.N σ τ))))
  have R : MEq G.N
      (evCM (mix G.N (fun v => evP (mix G.N σ τ) (sMat G.N (cmMul G.N (cmVar G.N 0) (cmVar G.N (2 * G.N * G.N))) v)) τV)
        (Reyn.conjM G.N))
      (conjQ G.N (evCM σ (cmVar G.N 0)) (conjQ G.N (evCM τ (cmVar G.N (2 * G.N * G.N)))
        (evCM τV (cmVar G.N (2 * G.N * G.N))))) :=
    meq_trans (ev_conjM G.N _) (meq_trans (conj_congr G.N X1 (mat_hi G.N _ τV)) (conj_comp G.N _ _ _))
  exact (L i j hi hj).trans (R i j hi hj).symm

end

end ConjInv

#print axioms ConjInv.meq_trans
#print axioms ConjInv.mul_congr
#print axioms ConjInv.star_congr
#print axioms ConjInv.conj_comp
#print axioms ConjInv.mat_lo
#print axioms ConjInv.mat_hi
#print axioms ConjInv.mat_sub
#print axioms ConjInv.ev_conjM
#print axioms ConjInv.conj_inv
