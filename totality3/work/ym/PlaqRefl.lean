/-
  ym/PlaqRefl — T45C-g7d step 3d: PlaqEv.plaq_refl with hypotheses only on the entries i, j < N (the lattice values
  of the reflection are known there), and the space-like analogue (plain renaming of the four links).
    sQ_extB                              Σ_{k<n} f = Σ_{k<n} g if f = g below n
    qMul_congrLB/RB, qStar_congrB, plaqQ_congrB, rtr_congrB   entrywise congruences below N
    plaq_reflB     the reflected time-like plaquette has the value of the mirror plaquette
    plaq_same      four links with the same values below N give the same plaquette value
  Lean 4 core only, no axioms.
-/
import ym.PlaqEv

namespace PlaqRefl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg TrCyc MirrorTr PlaqEv

theorem sQ_extB (f g : Nat → Q) : ∀ n : Nat, (∀ k, k < n → f k = g k) → sQ n f = sQ n g
  | 0, _ => rfl
  | n + 1, e => by
    rw [sQ_succ, sQ_succ, sQ_extB f g n (fun k hk => e k (Nat.lt_succ_of_lt hk)), e n (Nat.lt_succ_self n)]

theorem qMul_congrLB (N : Nat) (X X' Y : CQ) (e : ∀ i j, i < N → j < N → X i j = X' i j) (i j : Nat) (hi : i < N) :
    qMul N X Y i j = qMul N X' Y i j := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  refine pair_eq (sQ_extB _ _ N (fun k hk => ?_)) (sQ_extB _ _ N (fun k hk => ?_)) <;> rw [e i k hi hk]

theorem qMul_congrRB (N : Nat) (X Y Y' : CQ) (e : ∀ i j, i < N → j < N → Y i j = Y' i j) (i j : Nat) (hj : j < N) :
    qMul N X Y i j = qMul N X Y' i j := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  refine pair_eq (sQ_extB _ _ N (fun k hk => ?_)) (sQ_extB _ _ N (fun k hk => ?_)) <;> rw [e k j hk hj]

theorem qStar_congrB (N : Nat) (X X' : CQ) (e : ∀ i j, i < N → j < N → X i j = X' i j) (i j : Nat) (hi : i < N)
    (hj : j < N) : qStar X i j = qStar X' i j := by
  show ((X j i).1, ratR.neg (X j i).2) = ((X' j i).1, ratR.neg (X' j i).2)
  rw [e j i hj hi]

theorem rtr_congrB (N : Nat) (X Y : CQ) (e : ∀ i j, i < N → j < N → X i j = Y i j) : rtr N X = rtr N Y :=
  sQ_extB _ _ N (fun i hi => by show (X i i).1 = (Y i i).1; rw [e i i hi hi])

theorem plaqQ_congrB (N : Nat) (a b c d a' b' c' d' : CQ) (ea : ∀ i j, i < N → j < N → a i j = a' i j)
    (eb : ∀ i j, i < N → j < N → b i j = b' i j) (ec : ∀ i j, i < N → j < N → c i j = c' i j)
    (ed : ∀ i j, i < N → j < N → d i j = d' i j) (i j : Nat) (hi : i < N) (hj : j < N) :
    plaqQ N a b c d i j = plaqQ N a' b' c' d' i j := by
  unfold plaqQ
  refine (qMul_congrRB N _ _ _ (qStar_congrB N d d' ed) i j hj).trans ?_
  refine qMul_congrLB N _ _ _ (fun i j hi hj => ?_) i j hi
  refine (qMul_congrRB N _ _ _ (qStar_congrB N c c' ec) i j hj).trans ?_
  refine qMul_congrLB N _ _ _ (fun i j hi hj => ?_) i j hi
  exact (qMul_congrRB N _ _ _ eb i j hj).trans (qMul_congrLB N _ _ _ ea i j hi)

/-- **the reflected time-like plaquette has the value of the mirror plaquette (entries below N)** -/
theorem plaq_reflB (ρ ρ' : Nat → Q) (N : Nat) (A B C D A0 B0 C0 D0 : CM)
    (eA : ∀ i j, i < N → j < N → evCM ρ' A i j = qStar (evCM ρ A0) i j)
    (eB : ∀ i j, i < N → j < N → evCM ρ' B i j = evCM ρ D0 i j)
    (eC : ∀ i j, i < N → j < N → evCM ρ' C i j = qStar (evCM ρ C0) i j)
    (eD : ∀ i j, i < N → j < N → evCM ρ' D i j = evCM ρ B0 i j) :
    evP ρ' (reTr N (plaqCM N A B C D)) = evP ρ (reTr N (plaqCM N A0 B0 C0 D0)) := by
  rw [ev_plaq, ev_plaq]
  refine (rtr_congrB N _ _ (plaqQ_congrB N _ _ _ _ _ _ _ _ eA eB eC eD)).trans ?_
  have e2 : ∀ i j, plaqQ N (qStar (evCM ρ A0)) (evCM ρ D0) (qStar (evCM ρ C0)) (evCM ρ B0) i j =
      qMul N (qMul N (qMul N (qStar (evCM ρ A0)) (evCM ρ D0)) (evCM ρ C0)) (qStar (evCM ρ B0)) i j := by
    intro i j
    unfold plaqQ
    refine qMul_congrL N _ _ _ (fun i j => ?_) i j
    exact qMul_congrR N _ _ _ (qStar_star (evCM ρ C0)) i j
  rw [rtr_congr N _ _ e2]
  exact mirror_tr N _ _ _ _

/-- **links with the same values below N give the same plaquette value** -/
theorem plaq_same (ρ ρ' : Nat → Q) (N : Nat) (A B C D A0 B0 C0 D0 : CM)
    (eA : ∀ i j, i < N → j < N → evCM ρ' A i j = evCM ρ A0 i j)
    (eB : ∀ i j, i < N → j < N → evCM ρ' B i j = evCM ρ B0 i j)
    (eC : ∀ i j, i < N → j < N → evCM ρ' C i j = evCM ρ C0 i j)
    (eD : ∀ i j, i < N → j < N → evCM ρ' D i j = evCM ρ D0 i j) :
    evP ρ' (reTr N (plaqCM N A B C D)) = evP ρ (reTr N (plaqCM N A0 B0 C0 D0)) := by
  rw [ev_plaq, ev_plaq]
  exact rtr_congrB N _ _ (plaqQ_congrB N _ _ _ _ _ _ _ _ eA eB eC eD)

end PlaqRefl

#print axioms PlaqRefl.sQ_extB
#print axioms PlaqRefl.qMul_congrLB
#print axioms PlaqRefl.qMul_congrRB
#print axioms PlaqRefl.qStar_congrB
#print axioms PlaqRefl.rtr_congrB
#print axioms PlaqRefl.plaqQ_congrB
#print axioms PlaqRefl.plaq_reflB
#print axioms PlaqRefl.plaq_same
