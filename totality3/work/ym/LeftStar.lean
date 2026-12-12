/-
  ym/LeftStar — T45C-g7a step 7: the two-link integral of p(Y*·X) is h(p), for every Haar integral h of a gauge group
  G (HaarOK, IsGroup, equations in the first matrix).  X = the matrix of the first link, Y = that of the second.
    tau            the substitution Y ↦ Y* (the first matrix fixed)
    spec_star      p(Y*X) at (σ, ρ) = p(YX) at (σ, ρ ∘ tau)
    partH_star     ∫dX p(Y*X) ≡ tau(∫dX p(YX))
    gen_tau        tau carries the equations of G at Y into their ideal (IsGroup.inv)
    down           the shift of the second link to the first carries the ideal at Y to the ideal at X
    left_star      integN 2 (p(Y*X)) = h(p)                       (HaarOK.left at Y*, the ideal killed)
  Lean 4 core only, no axioms.
-/
import ym.IdealMap
import ym.MatEval
import ym.HaarSwap

namespace LeftStar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.IdAlg Open.YangMillsC.PartH
  HaarGenP HaarGenI HaarGenJ HaarGenS PlaqAlg MatEval

/-- the substitution Y ↦ Y* on the second matrix, the first matrix fixed -/
def tau (N v : Nat) : MP :=
  cond (isX N v) (mpV v) (shiftUp (2 * N * N) (sMat N (cmStar (cmVar N 0)) (v - 2 * N * N)))

theorem ev_tauX (N : Nat) (ρ : Nat → Q) (v : Nat) (hv : isX N v = true) : evP ρ (tau N v) = ρ v := by
  show evP ρ (cond (isX N v) _ _) = _; rw [hv]; exact evP_V ρ v

theorem ev_tauY (N : Nat) (ρ : Nat → Q) (w : Nat) :
    evP ρ (tau N (w + 2 * N * N)) = evP (fun u => ρ (u + 2 * N * N)) (sMat N (cmStar (cmVar N 0)) w) := by
  show evP ρ (cond (Nat.blt (w + 2 * N * N) (2 * N * N)) _ _) = _
  rw [blt_big, LibNatSub.add_sub_r]
  exact evP_up ρ _ _

theorem isX_lo (N c : Nat) (hc : c < 2 * N * N) : isX N (0 + c) = true := by
  rw [Nat.zero_add]; exact HaarSwap.blt_t hc

theorem isX_hi (N c : Nat) : isX N (2 * N * N + c) = false := by
  show Nat.blt (2 * N * N + c) (2 * N * N) = false
  rw [Nat.add_comm]; exact blt_big c _

theorem mix_lo (N : Nat) (σ ρ : Nat → Q) (c : Nat) (hc : c < 2 * N * N) : mix N σ ρ (0 + c) = σ (0 + c) := by
  show cond (isX N (0 + c)) _ _ = _; rw [isX_lo N c hc]; rfl

theorem mix_hi (N : Nat) (σ ρ : Nat → Q) (c : Nat) : mix N σ ρ (2 * N * N + c) = ρ (2 * N * N + c) := by
  show cond (isX N (2 * N * N + c)) _ _ = _; rw [isX_hi]; rfl

/-- the valuation after tau -/
def kt (N : Nat) (ρ : Nat → Q) : Nat → Q := fun v => evP ρ (tau N v)

theorem kt_hi (N : Nat) (ρ : Nat → Q) (i j : Nat) (hi : i < N) (hj : j < N) :
    kt N ρ (2 * N * N + 2 * (i * N + j)) = ρ (0 + 2 * (j * N + i) + 2 * N * N) ∧
      kt N ρ (2 * N * N + 2 * (i * N + j) + 1) = ratR.neg (ρ (0 + 2 * (j * N + i) + 1 + 2 * N * N)) := by
  constructor
  · show evP ρ (tau N (2 * N * N + 2 * (i * N + j))) = _
    rw [Nat.add_comm (2 * N * N) (2 * (i * N + j)), ev_tauY, SMatLook.look_re N _ i j hi hj]
    exact evP_V _ _
  · show evP ρ (tau N (2 * N * N + 2 * (i * N + j) + 1)) = _
    rw [show 2 * N * N + 2 * (i * N + j) + 1 = (2 * (i * N + j) + 1) + 2 * N * N by lib_nat, ev_tauY,
      SMatLook.look_im N _ i j hi hj]
    show evP _ (mpNeg (mpV _)) = _
    rw [evP_neg, evP_V]
    all_goals rfl

/-- **p(Y*X) at (σ, ρ) is p(YX) at (σ, ρ ∘ tau)** -/
theorem spec_star (N : Nat) (σ ρ : Nat → Q) (p : MP) :
    evP (mix N σ ρ) (atM N (cmMul N (cmStar (cmVar N (2 * N * N))) (cmVar N 0)) p) =
      evP (mix N σ (kt N ρ)) (atM N (cmMul N (cmVar N (2 * N * N)) (cmVar N 0)) p) := by
  refine atM_ext N _ _ _ _ (fun i j hi hj => ?_) p
  rw [ev_cmMul, ev_cmMul]
  refine qMul_ext N _ _ _ _ (fun i k hi hk => ?_) (fun k j hk hj => ?_) i j hi hj
  · rw [ev_cmStar]
    show ((evCM (mix N σ ρ) (cmVar N (2 * N * N)) k i).1, ratR.neg (evCM (mix N σ ρ) (cmVar N (2 * N * N)) k i).2) =
      evCM (mix N σ (kt N ρ)) (cmVar N (2 * N * N)) i k
    rw [ev_cmVar, ev_cmVar, Nat.add_assoc (2 * N * N) _ 1, Nat.add_assoc (2 * N * N) _ 1, mix_hi, mix_hi, mix_hi, mix_hi,
      ← Nat.add_assoc, ← Nat.add_assoc, (kt_hi N ρ i k hi hk).1, (kt_hi N ρ i k hi hk).2]
    show (ρ (2 * N * N + 2 * (k * N + i)), ratR.neg (ρ (2 * N * N + 2 * (k * N + i) + 1))) =
      (ρ (0 + 2 * (k * N + i) + 2 * N * N), ratR.neg (ρ (0 + 2 * (k * N + i) + 1 + 2 * N * N)))
    rw [show 0 + 2 * (k * N + i) + 2 * N * N = 2 * N * N + 2 * (k * N + i) by lib_nat,
      show 0 + 2 * (k * N + i) + 1 + 2 * N * N = 2 * N * N + 2 * (k * N + i) + 1 by lib_nat]
  · rw [ev_cmVar, ev_cmVar, Nat.add_assoc 0 _ 1, mix_lo N σ ρ _ (coord_lt0 N k j hk hj), mix_lo N σ ρ _ (coord_lt1 N k j hk hj),
      mix_lo N σ (kt N ρ) _ (coord_lt0 N k j hk hj), mix_lo N σ (kt N ρ) _ (coord_lt1 N k j hk hj)]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **∫dX p(Y*X) ≡ tau(∫dX p(YX))** -/
theorem partH_star (p : MP) :
    PEq (partH G.N h (atM G.N (cmMul G.N (cmStar (cmVar G.N (2 * G.N * G.N))) (cmVar G.N 0)) p))
      (subst (tau G.N) (partH G.N h (atM G.N (cmMul G.N (cmVar G.N (2 * G.N * G.N)) (cmVar G.N 0)) p))) := fun ρ => by
  rw [evP_subst, ev_partHG G h hh, ev_partHG G h hh]
  exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => by
    rw [ev_specH, ev_specH]; exact spec_star G.N σ ρ p)

theorem one_mulE (ρ : Nat → Q) (F : MP) : evP ρ (mpMul (mpC oneQ) F) = evP ρ F := by
  rw [evP_mul, evP_C]; show ratR.mul ratR.one (evP ρ F) = evP ρ F; lib_ring

/-- **tau carries the equations at Y into their ideal** -/
theorem gen_tau (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (g : MP) (hg : g ∈ G.at (2 * G.N * G.N)) :
    InId (G.at (2 * G.N * G.N)) (subst (tau G.N) g) := by
  obtain ⟨f, hf, e⟩ := SMatLook.mem_mp_inv (atM G.N (cmVar G.N (2 * G.N * G.N))) G.all hg
  rw [e]
  have h1 : InId (G.at 0) (atM G.N (cmStar (cmVar G.N 0)) f) := hgrp.inv f hf
  have h2 : InId (G.at (2 * G.N * G.N)) (shiftUp (2 * G.N * G.N) (atM G.N (cmStar (cmVar G.N 0)) f)) := by
    refine IdealMap.InId_map (G.at 0) _ (shiftUp (2 * G.N * G.N)) (fun ρ u => ρ (u + 2 * G.N * G.N))
      (fun ρ F => evP_up ρ _ F) (fun g0 hg0 => ?_) _ h1
    obtain ⟨f', hf', e'⟩ := SMatLook.mem_mp_inv (atM G.N (cmVar G.N 0)) G.all hg0
    rw [e']
    refine InId.congr _ _ (fun ρ => ?_) (InId.gen _ (mpC oneQ) (PlaqUnit.mem_mp (atM G.N (cmVar G.N (2 * G.N * G.N))) hf'))
    rw [one_mulE, evP_up, VarDec.ev_atVar _ _ _ f' (hOX f' hf'), VarDec.ev_atVar _ _ _ f' (hOX f' hf')]
    exact evP_ext (fun v => by rw [show 0 + v + 2 * G.N * G.N = 2 * G.N * G.N + v by lib_nat]) f'
  refine InId.congr _ _ (fun ρ => ?_) h2
  rw [evP_up, evP_subst, VarDec.ev_atVar _ _ _ f (hOX f hf)]
  show evP (fun u => ρ (u + 2 * G.N * G.N)) (subst (sMat G.N (cmStar (cmVar G.N 0))) f) = _
  rw [evP_subst]
  exact evP_ext (fun v => by
    show evP (fun u => ρ (u + 2 * G.N * G.N)) (sMat G.N (cmStar (cmVar G.N 0)) v) = evP ρ (tau G.N (2 * G.N * G.N + v))
    rw [Nat.add_comm (2 * G.N * G.N) v, ev_tauY]) f

/-- **the shift of the second link to the first carries the ideal at Y to the ideal at X** -/
theorem down (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (J : MP) (hJ : InId (G.at (2 * G.N * G.N)) J) :
    InId (G.at 0) (shiftP (2 * G.N * G.N) J) := by
  refine IdealMap.InId_map _ _ (shiftP (2 * G.N * G.N)) (fun ρ v => ρ (v - 2 * G.N * G.N))
    (fun ρ F => ev_shiftP ρ _ F) (fun g hg => ?_) J hJ
  obtain ⟨f, hf, e⟩ := SMatLook.mem_mp_inv (atM G.N (cmVar G.N (2 * G.N * G.N))) G.all hg
  rw [e]
  refine InId.congr _ _ (fun ρ => ?_) (InId.gen _ (mpC oneQ) (PlaqUnit.mem_mp (atM G.N (cmVar G.N 0)) hf))
  rw [one_mulE, ev_shiftP, VarDec.ev_atVar _ _ _ f (hOX f hf), VarDec.ev_atVar _ _ _ f (hOX f hf)]
  exact evP_ext (fun v => by
    show ρ (0 + v) = ρ (2 * G.N * G.N + v - 2 * G.N * G.N)
    rw [Nat.zero_add, LibNatSub.add_sub_l]) f

include hh in
theorem integN1_const (c : Q) : integN G h 1 (mpC c) = c := by
  show ratR.add (ratR.mul c (ratR.mul (h [(oneQ, [])]) ratR.one)) ratR.zero = c
  rw [show h [(oneQ, [])] = oneQ from hh.norm]
  show ratR.add (ratR.mul c (ratR.mul ratR.one ratR.one)) ratR.zero = c
  lib_ring

include hh in
/-- **the two-link integral of p(Y*X) is h(p)** -/
theorem left_star (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (p : MP) (hp : OnlyX G.N p) :
    integN G h 2 (atM G.N (cmMul G.N (cmStar (cmVar G.N (2 * G.N * G.N))) (cmVar G.N 0)) p) = h p := by
  have hL := hh.left p hp
  have hD1 := IdealMap.InId_map _ _ (subst (tau G.N)) (fun ρ v => evP ρ (tau G.N v)) (fun ρ F => evP_subst ρ _ F)
    (gen_tau G hgrp hOX) _ hL
  have hD2 := down G hOX _ hD1
  have kill := IdealMap.InId_kill G h hh hOX 1 0 Nat.zero_lt_one _ (by rw [Nat.zero_mul]; exact hD2)
  show integN G h (1 + 1) _ = _
  rw [integN_succ G h 1]
  rw [integN_peq G h hh 1
    (shiftP (2 * G.N * G.N) (partH G.N h (atM G.N (cmMul G.N (cmStar (cmVar G.N (2 * G.N * G.N))) (cmVar G.N 0)) p)))
    (mpAdd (mpC (h p)) (shiftP (2 * G.N * G.N) (subst (tau G.N)
      (mpSub (partH G.N h (atM G.N (cmMul G.N (cmVar G.N (2 * G.N * G.N)) (cmVar G.N 0)) p)) (mpC (h p)))))) (fun ρ => by
    rw [ev_shiftP, partH_star G h hh p (fun v => ρ (v - 2 * G.N * G.N)), evP_add, evP_C, ev_shiftP, evP_subst,
      evP_subst, evP_sub, evP_C]
    show _ = ratR.add (h p) (ratR.add _ (ratR.neg (h p)))
    lib_ring)]
  rw [integN_app, integN1_const G h hh, kill]
  show ratR.add (h p) ratR.zero = h p
  lib_ring

end

end LeftStar

#print axioms LeftStar.ev_tauY
#print axioms LeftStar.kt_hi
#print axioms LeftStar.spec_star
#print axioms LeftStar.partH_star
#print axioms LeftStar.gen_tau
#print axioms LeftStar.down
#print axioms LeftStar.integN1_const
#print axioms LeftStar.left_star
