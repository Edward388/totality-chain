/-
  ym/PlaqEv — T45C-g7d step 3c: the value of the Wilson plaquette term Re tr(A B C* D*) of stmt/clay/WilsonG at a
  point is the Re tr of the product of the evaluated link matrices, and a point ρ' at which the links of a
  time-like plaquette take the reflected values (A ↦ a*, B ↦ d, C ↦ c*, D ↦ b, read at ρ from the mirror plaquette
  a b c* d*) gives the plaquette the value of the mirror plaquette at ρ.
    ev_reTr      evP ρ (reTr N A) = rtr N (evCM ρ A)
    plaqCM       A B C* D*  (the shape of WilsonG.plaqM)
    ev_plaq      evP ρ (reTr N (plaqCM A B C D)) = rtr N (a b c* d*), a = evCM ρ A, …
    plaq_refl    the reflected plaquette has the value of the mirror plaquette
  Lean 4 core only, no axioms.
-/
import ym.MirrorTr
import stmt.clay.WilsonG

namespace PlaqEv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg TrCyc MirrorTr

theorem ev_reTr (ρ : Nat → Q) (N : Nat) (A : CM) : evP ρ (reTr N A) = rtr N (evCM ρ A) := by
  show evP ρ (sumR (fun i => (A i i).1) N) = sQ N (fun i => evP ρ (A i i).1)
  rw [evP_sumR]

/-- the shape A B C* D* of a plaquette matrix -/
def plaqCM (N : Nat) (A B C D : CM) : CM := cmMul N (cmMul N (cmMul N A B) (cmStar C)) (cmStar D)

/-- the shape a b c* d* of an evaluated plaquette -/
def plaqQ (N : Nat) (a b c d : CQ) : CQ := qMul N (qMul N (qMul N a b) (qStar c)) (qStar d)

theorem ev_plaqCM (ρ : Nat → Q) (N : Nat) (A B C D : CM) (i j : Nat) :
    evCM ρ (plaqCM N A B C D) i j = plaqQ N (evCM ρ A) (evCM ρ B) (evCM ρ C) (evCM ρ D) i j := by
  unfold plaqCM plaqQ
  rw [ev_cmMul]
  refine (qMul_congrR N _ _ _ (ev_cmStar ρ D) i j).trans ?_
  refine qMul_congrL N _ _ _ (fun i j => ?_) i j
  rw [ev_cmMul]
  refine (qMul_congrR N _ _ _ (ev_cmStar ρ C) i j).trans ?_
  exact qMul_congrL N _ _ _ (fun i j => ev_cmMul ρ N A B i j) i j

/-- **the value of a plaquette term** -/
theorem ev_plaq (ρ : Nat → Q) (N : Nat) (A B C D : CM) :
    evP ρ (reTr N (plaqCM N A B C D)) = rtr N (plaqQ N (evCM ρ A) (evCM ρ B) (evCM ρ C) (evCM ρ D)) := by
  rw [ev_reTr]; exact rtr_congr N _ _ (ev_plaqCM ρ N A B C D)

theorem plaqQ_congr (N : Nat) (a b c d a' b' c' d' : CQ) (ea : ∀ i j, a i j = a' i j) (eb : ∀ i j, b i j = b' i j)
    (ec : ∀ i j, c i j = c' i j) (ed : ∀ i j, d i j = d' i j) (i j : Nat) : plaqQ N a b c d i j = plaqQ N a' b' c' d' i j := by
  unfold plaqQ
  refine (qMul_congrR N _ _ _ (qStar_congr d d' ed) i j).trans ?_
  refine qMul_congrL N _ _ _ (fun i j => ?_) i j
  refine (qMul_congrR N _ _ _ (qStar_congr c c' ec) i j).trans ?_
  refine qMul_congrL N _ _ _ (fun i j => ?_) i j
  exact (qMul_congrR N _ _ _ eb i j).trans (qMul_congrL N _ _ _ ea i j)

/-- **the reflected time-like plaquette has the value of the mirror plaquette** -/
theorem plaq_refl (ρ ρ' : Nat → Q) (N : Nat) (A B C D A0 B0 C0 D0 : CM)
    (eA : ∀ i j, evCM ρ' A i j = qStar (evCM ρ A0) i j) (eB : ∀ i j, evCM ρ' B i j = evCM ρ D0 i j)
    (eC : ∀ i j, evCM ρ' C i j = qStar (evCM ρ C0) i j) (eD : ∀ i j, evCM ρ' D i j = evCM ρ B0 i j) :
    evP ρ' (reTr N (plaqCM N A B C D)) = evP ρ (reTr N (plaqCM N A0 B0 C0 D0)) := by
  rw [ev_plaq, ev_plaq]
  refine (rtr_congr N _ _ (plaqQ_congr N _ _ _ _ _ _ _ _ eA eB eC eD)).trans ?_
  have e2 : ∀ i j, plaqQ N (qStar (evCM ρ A0)) (evCM ρ D0) (qStar (evCM ρ C0)) (evCM ρ B0) i j =
      qMul N (qMul N (qMul N (qStar (evCM ρ A0)) (evCM ρ D0)) (evCM ρ C0)) (qStar (evCM ρ B0)) i j := by
    intro i j
    unfold plaqQ
    refine qMul_congrL N _ _ _ (fun i j => ?_) i j
    exact qMul_congrR N _ _ _ (qStar_star (evCM ρ C0)) i j
  rw [rtr_congr N _ _ e2]
  exact mirror_tr N _ _ _ _

end PlaqEv

#print axioms PlaqEv.ev_reTr
#print axioms PlaqEv.ev_plaqCM
#print axioms PlaqEv.ev_plaq
#print axioms PlaqEv.plaqQ_congr
#print axioms PlaqEv.plaq_refl
