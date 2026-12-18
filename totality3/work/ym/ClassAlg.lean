/-
  ym/ClassAlg — T45C-CL1-G-e step (e8): class polynomials form an algebra containing Re tr, for every gauge group.
  The class condition of ym/AutoRun.IsClass, f(X V X*) = f(V) modulo the equations of G on X, says that the defect
  f(X V X*) − f(V) lies in the ideal of the first link; this is closed under constants, sums, scalings, products and
  powers, and it holds for Re tr U, since Re tr(X V X*) − Re tr V = Re tr((X* X − 1) V).  So every polynomial in
  Re tr U, in particular every truncation of the one-plaquette Wilson weight exp(β Re tr U), is a class polynomial, and
  the finite Parseval identity (its character expansion in an orthogonal family) holds for it.
    defC, ev_defC             the defect and its values
    of_ideal, to_ideal        IsClass f ⇔ OnlyX f and the defect is in the ideal
    cls_const, cls_add, cls_scale, cls_mul, cls_pow, cls_sum   the closure properties
    tr_def                    Re tr((P − 1) V) = Re tr(P V) − Re tr V
    trU, trJ, cls_tr          Re tr U is a class polynomial
    ser, cls_ser              Σ_{k<K} c_k (Re tr U)^k is a class polynomial
    ser_pars                  **the orthogonal expansion of a truncated Wilson weight, for every gauge group**
  Lean 4 core only, no axioms.
-/
import ym.AutoRun
import ym.ConjInv
import ym.PlaqCert
import ym.PlaqEv

namespace ClassAlg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ
  PlaqAlg PlaqUnit MatEval AutoRun Open.YangMillsC.RatORing

section
variable (G : GG)

/-- the defect f(X V X*) − f(V) -/
def defC (f : MP) : MP := mpSub (atM G.N (Reyn.conjM G.N) f) (shiftB G 1 f)

theorem ev_defC (f : MP) (ρ : Nat → Q) : evP ρ (defC G f) =
    ratR.add (evP (fun v => evP ρ (sMat G.N (Reyn.conjM G.N) v)) f)
      (ratR.neg (evP (fun v => ρ (v + 1 * (2 * G.N * G.N))) f)) := by
  show evP ρ (mpSub (subst (sMat G.N (Reyn.conjM G.N)) f) (shiftUp (1 * (2 * G.N * G.N)) f)) = _
  rw [evP_sub, evP_subst, evP_up]
  rfl

theorem of_ideal (f : MP) (ho : OnlyX G.N f) (hi : IdealE G 1 (defC G f)) : IsClass G f := by
  obtain ⟨gs, o, e⟩ := hi
  refine ⟨ho, gs, fun g hg => ⟨Nat.le_antisymm (Nat.le_of_lt_succ (o g hg).1) (Nat.zero_le _), (o g hg).2⟩, fun c => ?_⟩
  have k : evC G.N (defC G f) c = ratR.add (evC G.N (atM G.N (Reyn.conjM G.N) f) c)
      (ratR.neg (evC G.N (shiftB G 1 f) c)) := by
    show evP _ (mpSub _ _) = _
    rw [evP_sub]
    rfl
  rw [HaarGenE.evC_add G, ← e c, k]
  generalize evC G.N (atM G.N (Reyn.conjM G.N) f) c = a
  generalize evC G.N (shiftB G 1 f) c = b
  lib_ring

theorem to_ideal (f : MP) (hf : IsClass G f) : IdealE G 1 (defC G f) := by
  obtain ⟨_, gs, o, e⟩ := hf
  refine ⟨gs, fun g hg => ⟨by rw [(o g hg).1]; exact Nat.lt_succ_self 0, (o g hg).2⟩, fun c => ?_⟩
  have k : evC G.N (defC G f) c = ratR.add (evC G.N (atM G.N (Reyn.conjM G.N) f) c)
      (ratR.neg (evC G.N (shiftB G 1 f) c)) := by
    show evP _ (mpSub _ _) = _
    rw [evP_sub]
    rfl
  rw [k, e c, HaarGenE.evC_add G]
  generalize evC G.N (shiftB G 1 f) c = b
  generalize evC G.N (idealP G gs) c = i
  lib_ring

/-! ## closure -/

theorem cls_const (a : Q) : IsClass G (mpC a) := by
  refine of_ideal G _ (onlyX_single G a [] (fun _ hv => nomatch hv)) ?_
  refine HaarGenE.ideal_ext G 1 [] _ (fun c => ?_) (HaarGenE.ideal_nil G 1)
  show ratR.zero = evP _ (defC G (mpC a))
  rw [ev_defC, evP_C, evP_C]
  generalize a = x
  lib_ring

theorem cls_add (f g : MP) (hf : IsClass G f) (hg : IsClass G g) : IsClass G (mpAdd f g) := by
  refine of_ideal G _ (HaarGenS.onlyX_app G.N _ _ hf.1 hg.1) ?_
  refine HaarGenE.ideal_ext G 1 (mpAdd (defC G f) (defC G g)) _ (fun c => ?_)
    (HaarGenE.ideal_app G 1 _ _ (to_ideal G f hf) (to_ideal G g hg))
  show evP _ (mpAdd (defC G f) (defC G g)) = evP _ (defC G (mpAdd f g))
  rw [evP_add, ev_defC, ev_defC, ev_defC, evP_add, evP_add]
  generalize evP (fun v => evP (valOf (2 * G.N * G.N) c) (sMat G.N (Reyn.conjM G.N) v)) f = a
  generalize evP (fun v => evP (valOf (2 * G.N * G.N) c) (sMat G.N (Reyn.conjM G.N) v)) g = a'
  generalize evP (fun v => valOf (2 * G.N * G.N) c (v + 1 * (2 * G.N * G.N))) f = b
  generalize evP (fun v => valOf (2 * G.N * G.N) c (v + 1 * (2 * G.N * G.N))) g = b'
  q_ring

theorem cls_mul (f g : MP) (hf : IsClass G f) (hg : IsClass G g) : IsClass G (mpMul f g) := by
  refine of_ideal G _ (HaarGenS.onlyX_mul G.N _ _ hf.1 hg.1) ?_
  refine HaarGenE.ideal_ext G 1
    (mpAdd (mpMul (defC G f) (atM G.N (Reyn.conjM G.N) g)) (mpMul (defC G g) (shiftB G 1 f))) _ (fun c => ?_)
    (HaarGenE.ideal_app G 1 _ _ (HaarGenE.ideal_mul G 1 _ _ (to_ideal G f hf))
      (HaarGenE.ideal_mul G 1 _ _ (to_ideal G g hg)))
  show evP _ (mpAdd (mpMul (defC G f) (subst (sMat G.N (Reyn.conjM G.N)) g))
    (mpMul (defC G g) (shiftUp (1 * (2 * G.N * G.N)) f))) = evP _ (defC G (mpMul f g))
  rw [evP_add, evP_mul, evP_mul, ev_defC, ev_defC, ev_defC, evP_mul, evP_mul, evP_subst, evP_up]
  generalize evP (fun v => evP (valOf (2 * G.N * G.N) c) (sMat G.N (Reyn.conjM G.N) v)) f = a
  generalize evP (fun v => evP (valOf (2 * G.N * G.N) c) (sMat G.N (Reyn.conjM G.N) v)) g = a'
  generalize evP (fun v => valOf (2 * G.N * G.N) c (v + 1 * (2 * G.N * G.N))) f = b
  generalize evP (fun v => valOf (2 * G.N * G.N) c (v + 1 * (2 * G.N * G.N))) g = b'
  q_ring

theorem cls_congr (f g : MP) (hg : OnlyX G.N g) (e : PEq f g) (hf : IsClass G f) : IsClass G g := by
  refine of_ideal G _ hg ?_
  refine HaarGenE.ideal_ext G 1 (defC G f) _ (fun c => ?_) (to_ideal G f hf)
  show evP _ (defC G f) = evP _ (defC G g)
  rw [ev_defC, ev_defC, e _, e _]

theorem cls_scale (a : Q) (f : MP) (hf : IsClass G f) : IsClass G (mpScale a [] f) := by
  refine cls_congr G (mpMul (mpC a) f) _ (only_scale G a f hf.1) (fun ρ => ?_) (cls_mul G _ _ (cls_const G a) hf)
  rw [evP_mul, evP_C, evP_scale]
  generalize evP ρ f = x
  show ratR.mul a x = ratR.mul (ratR.mul a ratR.one) x
  lib_ring

theorem cls_pow (f : MP) (hf : IsClass G f) : ∀ n : Nat, IsClass G (mpPow f n)
  | 0 => cls_const G oneQ
  | n + 1 => cls_mul G _ _ (cls_pow f hf n) hf

theorem cls_nil : IsClass G [] :=
  ⟨(fun _ ht => nomatch ht), [], (fun _ hg => nomatch hg), fun _ => rfl⟩

theorem cls_sum (f : Nat → MP) (hf : ∀ k, IsClass G (f k)) : ∀ n : Nat, IsClass G (sumR f n)
  | 0 => cls_nil G
  | n + 1 => cls_add G _ _ (cls_sum f hf n) (hf n)

end

/-! ## the trace -/

/-- Re tr((P − 1) V) = Re tr(P V) − Re tr V -/
theorem tr_def (N : Nat) (P V : CQ) :
    sQ N (fun k => sQ N (fun l => ratR.add (ratR.mul (ratR.add (P k l).1 (ratR.neg (dl k l))) (V l k).1)
      (ratR.neg (ratR.mul (P k l).2 (V l k).2)))) = ratR.add (rtr N (qMul N P V)) (ratR.neg (rtr N V)) := by
  have e : ∀ k l, ratR.add (ratR.mul (ratR.add (P k l).1 (ratR.neg (dl k l))) (V l k).1)
      (ratR.neg (ratR.mul (P k l).2 (V l k).2)) =
      ratR.add (ratR.add (ratR.mul (P k l).1 (V l k).1) (ratR.neg (ratR.mul (P k l).2 (V l k).2)))
        (ratR.neg (ratR.mul (dl k l) (V l k).1)) := fun k l => by
    generalize (P k l).1 = p; generalize (P k l).2 = p'; generalize (V l k).1 = v; generalize (V l k).2 = v'
    generalize dl k l = d
    lib_ring
  refine Eq.trans (sQ_ext N _ _ (fun k => sQ_ext N _ _ (fun l => e k l))) ?_
  refine Eq.trans (sQ_add2 N N
    (fun k l => ratR.add (ratR.mul (P k l).1 (V l k).1) (ratR.neg (ratR.mul (P k l).2 (V l k).2)))
    (fun k l => ratR.neg (ratR.mul (dl k l) (V l k).1))) ?_
  rw [sQ_neg2 N N (fun k l => ratR.mul (dl k l) (V l k).1), sQ_diag N (fun k l => (V l k).1)]
  rfl

theorem rtr_lt (N : Nat) (A B : CQ) (e : ConjInv.MEq N A B) : rtr N A = rtr N B :=
  sQ_ext_lt N _ _ (fun i hi => congrArg Prod.fst (e i i hi hi))

/-- Re tr U as a polynomial in the first matrix -/
def trU (N : Nat) : MP := reTr N (cmVar N 0)

theorem only_trU (N : Nat) : OnlyX N (trU N) := by
  have k := LatVars.cm_var (fun v => isX N v = true) N 0 (fun r hr => by
    show isX N (0 * (2 * N * N) + r) = true
    rw [Nat.zero_mul, Nat.zero_add]
    exact CandPoly.isX_lt N r hr)
  rw [Nat.zero_mul] at k
  exact LatVars.vars_reTr (fun v => isX N v = true) N (cmVar N 0) k

/-- Re tr((X* X − 1) V) as a combination of the unitarity equations of X -/
def trJ (N : Nat) : MP :=
  sumR (fun k => sumR (fun l =>
    mpSub (mpMul (shiftUp (0 * (2 * N * N)) (uRe N k l)) (cmVar N (2 * N * N) l k).1)
      (mpMul (shiftUp (0 * (2 * N * N)) (uIm N k l)) (cmVar N (2 * N * N) l k).2)) N) N

theorem ev_trJ (N : Nat) (ρ : Nat → Q) : evP ρ (trJ N) =
    ratR.add (rtr N (qMul N (qMul N (qStar (evCM ρ (cmVar N 0))) (evCM ρ (cmVar N 0))) (evCM ρ (cmVar N (2 * N * N)))))
      (ratR.neg (rtr N (evCM ρ (cmVar N (2 * N * N))))) := by
  rw [← tr_def]
  show evP ρ (sumR _ N) = _
  rw [evP_sumR]
  refine sQ_ext N _ _ (fun k => ?_)
  rw [evP_sumR]
  refine sQ_ext N _ _ (fun l => ?_)
  have er : evP ρ (shiftUp (0 * (2 * N * N)) (uRe N k l)) =
      ratR.add (qMul N (qStar (evCM ρ (cmVar N 0))) (evCM ρ (cmVar N 0)) k l).1 (ratR.neg (dl k l)) := by
    rw [evP_up, Nat.zero_mul]
    exact ev_uRe ρ N 0 k l
  have ei : evP ρ (shiftUp (0 * (2 * N * N)) (uIm N k l)) =
      (qMul N (qStar (evCM ρ (cmVar N 0))) (evCM ρ (cmVar N 0)) k l).2 := by
    rw [evP_up, Nat.zero_mul]
    exact ev_uIm ρ N 0 k l
  rw [evP_sub, evP_mul, evP_mul, er, ei]
  rfl

theorem sh_var (N : Nat) (ρ : Nat → Q) :
    ConjInv.MEq N (evCM (fun v => ρ (v + 1 * (2 * N * N))) (cmVar N 0)) (evCM ρ (cmVar N (2 * N * N))) :=
  fun i j _ _ => by
    rw [ev_cmVar, ev_cmVar]
    have e1 : ∀ a B : Nat, 0 + a + 1 * B = B + a := fun a B => by rw [Nat.zero_add, Nat.one_mul, Nat.add_comm]
    have e2 : ∀ a B : Nat, 0 + a + 1 + 1 * B = B + a + 1 := fun a B => by
      rw [Nat.zero_add, Nat.one_mul, Nat.add_right_comm, Nat.add_comm a B]
    show (ρ (0 + 2 * (i * N + j) + 1 * (2 * N * N)), ρ (0 + 2 * (i * N + j) + 1 + 1 * (2 * N * N))) = _
    rw [e1, e2]

/-- the defect of Re tr U is the combination trJ of the unitarity equations -/
theorem ev_trD (G : GG) (ρ : Nat → Q) : evP ρ (defC G (trU G.N)) = evP ρ (trJ G.N) := by
  rw [ev_defC, ev_trJ]
  show ratR.add (evP _ (reTr G.N (cmVar G.N 0))) (ratR.neg (evP _ (reTr G.N (cmVar G.N 0)))) = _
  rw [PlaqEv.ev_reTr, PlaqEv.ev_reTr, rtr_lt G.N _ _ (sh_var G.N ρ),
    rtr_lt G.N _ _ (ConjInv.meq_trans (ConjInv.mat_sub G.N ρ (Reyn.conjM G.N)) (ConjInv.ev_conjM G.N ρ))]
  generalize evCM ρ (cmVar G.N 0) = X
  generalize evCM ρ (cmVar G.N (2 * G.N * G.N)) = V
  have e : rtr G.N (ConjInv.conjQ G.N X V) = rtr G.N (qMul G.N (qMul G.N (qStar X) X) V) :=
    (TrCyc.rtr_comm G.N (qMul G.N X V) (qStar X)).trans
      (rtr_lt G.N _ _ (ConjInv.meq_symm (ConjInv.assoc G.N (qStar X) X V)))
  rw [e]

theorem ideal_trJ (G : GG) : IdealE G 1 (trJ G.N) :=
  PlaqCert.ideal_sumR G 1 _ G.N (fun k hk => PlaqCert.ideal_sumR G 1 _ G.N (fun l hl =>
    PlaqCert.ideal_sub G 1 _ _
      (HaarGenE.ideal_mul G 1 _ _ (PlaqCert.ideal_base G 1 0 _ (mem_uRe G k l hk hl) (only_uRe G.N k l hk hl) (Nat.lt_succ_self 0)))
      (HaarGenE.ideal_mul G 1 _ _ (PlaqCert.ideal_base G 1 0 _ (mem_uIm G k l hk hl) (only_uIm G.N k l hk hl) (Nat.lt_succ_self 0)))))

/-- **Re tr U is a class polynomial of every gauge group** -/
theorem cls_tr (G : GG) : IsClass G (trU G.N) :=
  of_ideal G _ (only_trU G.N)
    (HaarGenE.ideal_ext G 1 (trJ G.N) _ (fun _ => (ev_trD G _).symm) (ideal_trJ G))

/-! ## truncated weights -/

/-- Σ_{k<K} c_k (Re tr U)^k -/
def ser (N : Nat) (cs : Nat → Q) (K : Nat) : MP := sumR (fun k => mpScale (cs k) [] (mpPow (trU N) k)) K

theorem cls_ser (G : GG) (cs : Nat → Q) (K : Nat) : IsClass G (ser G.N cs K) :=
  cls_sum G _ (fun k => cls_scale G (cs k) _ (cls_pow G _ (cls_tr G) k)) K

/-- **the orthogonal expansion of a truncated weight**: for w = Σ_{k<K} c_k (Re tr U)^k (for c_k = β^k/k! the
    truncated one-plaquette Wilson weight) and every polynomial q, h(w q) = Σ_{i<L} (h(w u_i)/n_i) h(q u_i) with
    (u_i, n_i) the finite orthogonal family of w -/
theorem ser_pars (G : GG) (h : MP → Q) (hh : HaarOK G h) (cs : Nat → Q) (K : Nat) (q : MP) (hq : OnlyX G.N q) :
    h (mpMul (ser G.N cs K) q) = ExpProdE.sumR ratR
      (fun i => ratR.mul (ratR.mul (h (mpMul (ser G.N cs K) ((fam h (cands G h (ser G.N cs K))).us i)))
          (invQ ((fam h (cands G h (ser G.N cs K))).n i)))
        (h (mpMul q ((fam h (cands G h (ser G.N cs K))).us i)))) (fam h (cands G h (ser G.N cs K))).L :=
  class_pars G h hh _ (cls_ser G cs K) q hq

end ClassAlg

#print axioms ClassAlg.ev_defC
#print axioms ClassAlg.of_ideal
#print axioms ClassAlg.to_ideal
#print axioms ClassAlg.cls_const
#print axioms ClassAlg.cls_add
#print axioms ClassAlg.cls_mul
#print axioms ClassAlg.cls_congr
#print axioms ClassAlg.cls_scale
#print axioms ClassAlg.cls_pow
#print axioms ClassAlg.cls_nil
#print axioms ClassAlg.cls_sum
#print axioms ClassAlg.tr_def
#print axioms ClassAlg.only_trU
#print axioms ClassAlg.ev_trJ
#print axioms ClassAlg.sh_var
#print axioms ClassAlg.ev_trD
#print axioms ClassAlg.ideal_trJ
#print axioms ClassAlg.cls_tr
#print axioms ClassAlg.cls_ser
#print axioms ClassAlg.ser_pars
